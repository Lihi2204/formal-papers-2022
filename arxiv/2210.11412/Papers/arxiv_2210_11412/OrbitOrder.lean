module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412v2, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2210_11412.QuasiInvariantSupersets
public import Papers.arxiv_2210_11412.InvariantSupersets

/-!
# Orbit Preorder, Existential Characterizations of `P₂`, and Indivisibility

This module formalizes the forward-orbit order `orbitLE`, the existential characterizations of
`P₂(φ, G, u)` both when all forward orbits are infinite and for arbitrary self-maps, the
cofinite-orbit characterizations and explicit `P₂` construction from a full forward orbit, and
the indivisibility property of `P₂`-triples under composition, all proved under standard Lean
axioms.

## Main declarations

- `orbitLE`, `isPreorder_orbitLE`, `isPartialOrder_orbitLE_iff`,
  `isPartialOrder_orbitLE_of_forall_infinite`, `finTwoSwap`,
  `finTwoSwap_orbitLE_not_antisymm`: orbit preorder, antisymmetry criterion, and `Fin 2`
  counterexample.
- `exists_satisfiesP2_tfae_of_forall_infinite`,
  `exists_satisfiesP2_iff_totalOrder_of_forall_infinite`, `isTotalOrder_orbitLE_succ`,
  `not_exists_satisfiesP2_sum_succ`: seven-way equivalence for infinite-orbit maps and witnesses.
- `infiniteOrbitSet`, `finiteOrbitSet`, `mapsTo_infiniteOrbitSet`, `mapsTo_finiteOrbitSet`,
  `disjoint_infiniteOrbitSet_finiteOrbitSet`, `infiniteOrbitSet_union_finiteOrbitSet`,
  `isPartialOrder_orbitLE_infiniteOrbitSet`,
  `exists_satisfiesP2_iff_totalOrder_infiniteOrbitSet`, `mixedOrbitMap`,
  `exists_satisfiesP2_mixedOrbitMap`: general `P₂` existence equivalence on arbitrary self-maps.
- `isTotal_orbitLE_of_forwardOrbit_eq_univ`, `isTotalOrder_orbitLE_of_forwardOrbit_eq_univ`,
  `exists_cofinite_and_satisfiesP2_tfae`, `orbitMaxIndex`, `orbitMaxPoint`, `orbitMaxSuperset`,
  `isGreatest_orbitMaxIndex`, `satisfiesP2_of_forwardOrbit_eq_univ_explicit`,
  `forwardOrbit_conj_succ_eq_univ`, `altParityShift`,
  `forwardOrbit_altParityShift_zero_eq_univ`, `altParityShift_ne_succ`: full-orbit order
  properties, four-way cofinite-orbit equivalence, explicit construction, and conjugate examples.
- `eq_id_of_satisfiesP2_comp_of_injective`, `eq_id_of_satisfiesP2_comp`,
  `eq_id_of_bijective_of_interval_max_via_irreducibility`: indivisibility of `P₂`-triples and
  deduction for bijective interval-max-superset maps on `ℕ`.

## Source correspondence

Corresponds to `article.tex`, Sections 7.3 and 7.4
(lines 879–1005):

- Definition 7.3 (`article.tex:879–882`): `orbitLE`, `isPreorder_orbitLE`,
  `isPartialOrder_orbitLE_iff`, `isPartialOrder_orbitLE_of_forall_infinite`, `finTwoSwap`,
  `finTwoSwap_orbitLE_not_antisymm`.
- Proposition 7.5 (`article.tex:886–911`):
  `exists_satisfiesP2_tfae_of_forall_infinite`,
  `exists_satisfiesP2_iff_totalOrder_of_forall_infinite`, `isTotalOrder_orbitLE_succ`,
  `not_exists_satisfiesP2_sum_succ`.
- Corollary 7.1 (`article.tex:915–922`): `infiniteOrbitSet`, `finiteOrbitSet`,
  `mapsTo_infiniteOrbitSet`, `mapsTo_finiteOrbitSet`,
  `disjoint_infiniteOrbitSet_finiteOrbitSet`, `infiniteOrbitSet_union_finiteOrbitSet`,
  `isPartialOrder_orbitLE_infiniteOrbitSet`,
  `exists_satisfiesP2_iff_totalOrder_infiniteOrbitSet`, `mixedOrbitMap`,
  `exists_satisfiesP2_mixedOrbitMap`.
- Lemma 7.3 (`article.tex:924–929`):
  `isTotal_orbitLE_of_forwardOrbit_eq_univ`, `isTotalOrder_orbitLE_of_forwardOrbit_eq_univ`.
- Proposition 7.6 (`article.tex:937–955`): `exists_cofinite_and_satisfiesP2_tfae`.
- Explicit construction (`article.tex:958–972`): `orbitMaxIndex`, `orbitMaxPoint`,
  `orbitMaxSuperset`, `isGreatest_orbitMaxIndex`, `satisfiesP2_of_forwardOrbit_eq_univ_explicit`.
- Remark 7.1 (`article.tex:976–983`): `forwardOrbit_conj_succ_eq_univ`, `altParityShift`,
  `forwardOrbit_altParityShift_zero_eq_univ`, `altParityShift_ne_succ`.
- Proposition 7.7 (`article.tex:988–1005`) and Section 6.2 remark deduction:
  `eq_id_of_satisfiesP2_comp_of_injective`, `eq_id_of_satisfiesP2_comp`,
  `eq_id_of_bijective_of_interval_max_via_irreducibility`.
-/

public section

namespace Papers.arxiv_2210_11412

open Dynamics

section OrbitOrderDef

/-- The forward-orbit preorder `orbitLE φ a b`, defined by `b ∈ forwardOrbit φ a`. -/
def orbitLE {I : Type*} (φ : I → I) (a b : I) : Prop :=
  b ∈ forwardOrbit φ a

/-- Definitional unfolding of `orbitLE`. -/
lemma orbitLE_def {I : Type*} (φ : I → I) (a b : I) :
    orbitLE φ a b = (b ∈ forwardOrbit φ a) := by
  rfl

/-- Characterization of `orbitLE`. -/
@[simp, grind =]
lemma orbitLE_iff {I : Type*} {φ : I → I} {a b : I} :
    orbitLE φ a b ↔ b ∈ forwardOrbit φ a := by
  rfl

/-- For every self-map `φ : I → I`, `orbitLE φ` is a preorder (reflexive and transitive). -/
theorem isPreorder_orbitLE {I : Type*} (φ : I → I) : IsPreorder I (orbitLE φ) where
  refl a := orbitLE_iff.mpr (mem_forwardOrbit_self φ a)
  trans a b c hab hbc := by
    rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hab) with ⟨m, rfl⟩
    rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hbc) with ⟨n, rfl⟩
    exact orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨n + m, Function.iterate_add_apply φ n m a⟩)

private lemma iterate_eq_of_fix {I : Type*} {φ : I → I} {x : I} (hx : φ x = x) :
    ∀ k : ℕ, (φ^[k]) x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_eq_of_fix hx k, hx]

/-- `orbitLE φ` is a partial order on `I` if and only if every periodic point of `φ` is a fixed
point (equivalently, `φ` has no periodic point of minimal period at least `2`). -/
theorem isPartialOrder_orbitLE_iff {I : Type*} (φ : I → I) :
    IsPartialOrder I (orbitLE φ) ↔ ∀ x : I, ∀ n : ℕ, 0 < n → (φ^[n]) x = x → φ x = x := by
  constructor
  · intro hpo x n hn hiter
    have hle1 : orbitLE φ x (φ x) :=
      orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨1, Function.iterate_one φ ▸ rfl⟩)
    have hle2 : orbitLE φ (φ x) x := by
      refine orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨n - 1, ?_⟩)
      rw [← Function.iterate_succ_apply φ (n - 1) x, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, hiter]
    exact (hpo.antisymm x (φ x) hle1 hle2).symm
  · intro hfix
    have hpre := isPreorder_orbitLE φ
    refine { refl := hpre.refl, trans := hpre.trans, antisymm := fun a b hab hba ↦ ?_ }
    rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hab) with ⟨m, rfl⟩
    rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hba) with ⟨k, hk⟩
    have hkm : (φ^[k + m]) a = a := by rw [Function.iterate_add_apply, hk]
    rcases Nat.eq_zero_or_pos (k + m) with h0 | hpos
    · rw [Nat.eq_zero_of_add_eq_zero_left h0, Function.iterate_zero_apply]
    · exact (iterate_eq_of_fix (hfix a (k + m) hpos hkm) m).symm

/-- Whenever every forward orbit of `φ : I → I` is infinite, `orbitLE φ` is a partial order
on `I`. -/
theorem isPartialOrder_orbitLE_of_forall_infinite {I : Type*} {φ : I → I}
    (hinf : ∀ a : I, (forwardOrbit φ a).Infinite) : IsPartialOrder I (orbitLE φ) := by
  refine (isPartialOrder_orbitLE_iff φ).mpr fun x n hn hiter ↦ ?_
  have hinj := (forwardOrbit_infinite_iff_injective φ x).mp (hinf x)
  exact (Nat.ne_of_gt hn (hinj (by simpa only [Function.iterate_zero_apply] using hiter))).elim

/-- The involution on `Fin 2` swapping `0` and `1`. -/
def finTwoSwap (x : Fin 2) : Fin 2 :=
  if x = 0 then 1 else 0

/-- Definitional unfolding of `finTwoSwap`. -/
lemma finTwoSwap_def (x : Fin 2) :
    finTwoSwap x = if x = 0 then 1 else 0 := by
  rfl

/-- Evaluation of `finTwoSwap` at `0`. -/
@[simp, grind =]
lemma finTwoSwap_zero : finTwoSwap 0 = 1 := by
  rfl

/-- Evaluation of `finTwoSwap` at `1`. -/
@[simp, grind =]
lemma finTwoSwap_one : finTwoSwap 1 = 0 := by
  rfl

/-- On `Fin 2`, `finTwoSwap` has a full forward orbit `forwardOrbit finTwoSwap 0 = Set.univ`, yet
`orbitLE finTwoSwap` is not antisymmetric and hence not a partial order. -/
theorem finTwoSwap_orbitLE_not_antisymm :
    forwardOrbit finTwoSwap 0 = Set.univ ∧ ¬ IsPartialOrder (Fin 2) (orbitLE finTwoSwap) := by
  constructor
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    fin_cases x
    · exact mem_forwardOrbit_self finTwoSwap 0
    · exact mem_forwardOrbit_iff.mpr ⟨1, by simp⟩
  · intro hpo
    have hfix := (isPartialOrder_orbitLE_iff finTwoSwap).mp hpo 0 2 (by omega)
      (by simp [Function.iterate_succ_apply'])
    simp at hfix

end OrbitOrderDef

section InfiniteOrbitsP2Equiv

private lemma forwardOrbit_infinite_of_mem {I : Type*} {φ : I → I} {a b : I}
    (ha : (forwardOrbit φ a).Infinite) (hb : b ∈ forwardOrbit φ a) :
    (forwardOrbit φ b).Infinite := fun hbfin ↦
  (Set.disjoint_left.mp (disjoint_forwardOrbit_of_infinite_of_finite ha hbfin) hb)
    (mem_forwardOrbit_self φ b)

private lemma orbitLE_iterate_of_step {I J : Type*} {φ : I → I} {a : J → I} {l : J → J}
    (hstep : ∀ x : J, orbitLE φ (a x) (a (l x))) :
    ∀ (k : ℕ) (x : J), orbitLE φ (a x) (a ((l^[k]) x))
  | 0, x => (isPreorder_orbitLE φ).refl (a x)
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (isPreorder_orbitLE φ).trans _ _ _ (orbitLE_iterate_of_step hstep k x)
      (hstep ((l^[k]) x))

/-- Seven-way equivalence characterizing the existence of `(G, u)` satisfying `SatisfiesP2 φ G u`
when every forward orbit of `φ : I → I` is infinite. -/
theorem exists_satisfiesP2_tfae_of_forall_infinite {I : Type*} {φ : I → I}
    (hinf : ∀ a : I, (forwardOrbit φ a).Infinite) :
    List.TFAE
      [ ∃ (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I),
          SatisfiesP2 φ G u,
        ∀ s : NonemptyFinset I, ((⋂ a ∈ s.1, forwardOrbit φ a) ∩ (s.1 : Set I)).Nonempty,
        orbitIntersectionDomain φ = Set.univ ∧
          ∀ (s : NonemptyFinset I) (hs : s ∈ orbitIntersectionDomain φ),
            ((⋂ a ∈ s.1, forwardOrbit φ a) ∩ (s.1 : Set I)) = {orbitMeet φ ⟨s, hs⟩},
        orbitIntersectionDomain φ = Set.univ ∧
          ∀ (s : NonemptyFinset I) (hs : s ∈ orbitIntersectionDomain φ),
            orbitMeet φ ⟨s, hs⟩ ∈ s.1,
        ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → I), Function.Injective a →
          ∃ d : Fin n, ∃ m : Fin n → ℕ, m d = 0 ∧ ∀ i : Fin n, a d = (φ^[m i]) (a i),
        ∀ a b : I, a ≠ b → (∃ n : ℕ, a = (φ^[n]) b) ∨ (∃ n : ℕ, b = (φ^[n]) a),
        IsPartialOrder I (orbitLE φ) ∧ Std.Total (orbitLE φ) ] := by
  classical
  have hpo : IsPartialOrder I (orbitLE φ) := isPartialOrder_orbitLE_of_forall_infinite hinf
  tfae_have 1 → 2 := by
    rintro ⟨G, u, hP2⟩ s
    refine ⟨u s, Set.mem_iInter₂.mpr fun a ha ↦ ?_,
      Finset.mem_coe.mpr (satisfiesP2_iff.mp hP2 s).1⟩
    exact (mem_forwardOrbit_of_satisfiesP1_of_infinite hP2.satisfiesP1
      ((satisfiesP2_iff.mp hP2 s).2.1 ha) (hinf a)).1
  tfae_have 2 → 3 := by
    intro h2
    have hdom : orbitIntersectionDomain φ = Set.univ :=
      Set.eq_univ_of_forall fun s ↦
        let ⟨x, hx, _⟩ := h2 s
        mem_orbitIntersectionDomain_iff.mpr ⟨x, hx⟩
    refine ⟨hdom, fun s hs ↦ ?_⟩
    have hall_eq : ∀ x ∈ (⋂ a ∈ s.1, forwardOrbit φ a) ∩ (s.1 : Set I),
        x = orbitMeet φ ⟨s, hs⟩ := by
      rintro x ⟨hx_inter, hxs⟩
      have hle1 : orbitLE φ (orbitMeet φ ⟨s, hs⟩) x := by
        rw [orbitLE_iff, ← iInter_forwardOrbit_eq_forwardOrbit_orbitMeet s hs]
        exact hx_inter
      have hle2 : orbitLE φ x (orbitMeet φ ⟨s, hs⟩) :=
        orbitLE_iff.mpr
          (Set.mem_iInter₂.mp (orbitMeet_mem_iInter φ ⟨s, hs⟩) x (Finset.mem_coe.mp hxs))
      exact hpo.antisymm x (orbitMeet φ ⟨s, hs⟩) hle2 hle1
    obtain ⟨x₀, hx₀⟩ := h2 s
    have hmeet_mem := hall_eq x₀ hx₀ ▸ hx₀
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨hall_eq x, fun hxeq ↦ hxeq ▸ hmeet_mem⟩
  tfae_have 3 → 4 := by
    rintro ⟨hdom, hsing⟩
    refine ⟨hdom, fun s hs ↦ ?_⟩
    have hmem : orbitMeet φ ⟨s, hs⟩ ∈ (⋂ a ∈ s.1, forwardOrbit φ a) ∩ (s.1 : Set I) := by
      rw [hsing s hs]; exact Set.mem_singleton _
    exact Finset.mem_coe.mp hmem.2
  tfae_have 4 → 1 := fun ⟨hdom, hmem⟩ ↦
    exists_satisfiesP2_of_orbitIntersectionDomain_eq_univ hdom hmem
  tfae_have 4 → 5 := by
    rintro ⟨hdom, hmem⟩ n hn a _
    let s : NonemptyFinset I :=
      ⟨Finset.univ.image a, ⟨a ⟨0, hn⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩⟩
    have hs : s ∈ orbitIntersectionDomain φ := hdom ▸ Set.mem_univ s
    rcases Finset.mem_image.mp (hmem s hs) with ⟨d, _, hd_eq⟩
    refine ⟨d, fun i ↦ orbitHitTime φ (a i) (a d), orbitHitTime_self φ (a d), fun i ↦ ?_⟩
    have had_orb : a d ∈ forwardOrbit φ (a i) :=
      hd_eq ▸ Set.mem_iInter₂.mp (orbitMeet_mem_iInter φ ⟨s, hs⟩) (a i)
        (Finset.mem_image_of_mem a (Finset.mem_univ i))
    exact (iterate_orbitHitTime had_orb).symm
  tfae_have 5 → 2 := by
    intro h5 s
    let e : Fin s.1.card ≃ s.1 := s.1.equivFin.symm
    let a : Fin s.1.card → I := fun i ↦ (e i).1
    obtain ⟨d, m, _, hm⟩ :=
      h5 s.1.card s.2.card_pos a (Subtype.val_injective.comp e.injective)
    refine ⟨a d, Set.mem_iInter₂.mpr fun x hx ↦ ?_, Finset.mem_coe.mpr (e d).2⟩
    let i : Fin s.1.card := e.symm ⟨x, hx⟩
    have hai : a i = x := by dsimp only [a, i]; simp
    exact mem_forwardOrbit_iff.mpr ⟨m i, by rw [← hai, ← hm i]⟩
  tfae_have 5 → 6 := by
    intro h5 a b hab
    let f : Fin 2 → I := fun i ↦ if i = 0 then a else b
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, hab, hab.symm] at hij ⊢
    obtain ⟨d, m, _, hm⟩ := h5 2 (by omega) f hinj
    fin_cases d
    · exact Or.inl ⟨m 1, by simpa [f] using hm 1⟩
    · exact Or.inr ⟨m 0, by simpa [f] using hm 0⟩
  tfae_have 6 → 5 := by
    intro h6 n hn a _
    have hex_top : ∃ d : Fin n, ∀ i : Fin n, a d ∈ forwardOrbit φ (a i) := by
      by_contra hno
      push Not at hno
      let l : Fin n → Fin n := fun d ↦ (hno d).choose
      have hl_not : ∀ d : Fin n, a d ∉ forwardOrbit φ (a (l d)) := fun d ↦ (hno d).choose_spec
      have hl_step : ∀ d : Fin n, orbitLE φ (a d) (a (l d)) := by
        intro d
        have hne : a d ≠ a (l d) := fun heq ↦ hl_not d (heq ▸ mem_forwardOrbit_self φ (a d))
        rcases h6 (a d) (a (l d)) hne with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact (hl_not d (mem_forwardOrbit_iff.mpr ⟨k, hk.symm⟩)).elim
        · exact orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨k, hk.symm⟩)
      obtain ⟨p, q, hpq, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (l^[k]) ⟨0, hn⟩)
      have hcyc : ∃ d : Fin n, ∃ e : ℕ, 0 < e ∧ (l^[e]) d = d := by
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact ⟨(l^[p]) ⟨0, hn⟩, q - p, Nat.sub_pos_of_lt hlt,
            by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]⟩
        · exact ⟨(l^[q]) ⟨0, hn⟩, p - q, Nat.sub_pos_of_lt hgt,
            by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq]⟩
      obtain ⟨d, e, he_pos, he_eq⟩ := hcyc
      have hback := orbitLE_iterate_of_step hl_step (e - 1) (l d)
      have hle_eq : (l^[e - 1]) (l d) = d := by
        rw [← Function.iterate_succ_apply l (e - 1) d, Nat.succ_eq_add_one,
          Nat.sub_add_cancel he_pos, he_eq]
      rw [hle_eq] at hback
      exact hl_not d (orbitLE_iff.mp hback)
    obtain ⟨d, hd⟩ := hex_top
    exact ⟨d, fun i ↦ orbitHitTime φ (a i) (a d), orbitHitTime_self φ (a d),
      fun i ↦ (iterate_orbitHitTime (hd i)).symm⟩
  tfae_have 6 ↔ 7 := by
    constructor
    · intro h6
      refine ⟨hpo, ⟨fun a b ↦ ?_⟩⟩
      by_cases hab : a = b
      · exact Or.inl (hab ▸ (isPreorder_orbitLE φ).refl a)
      · rcases h6 a b hab with ⟨n, hn⟩ | ⟨n, hn⟩
        · exact Or.inr (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨n, hn.symm⟩))
        · exact Or.inl (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨n, hn.symm⟩))
    · rintro ⟨_, htot⟩ a b _
      rcases htot.total a b with hab | hba
      · rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hab) with ⟨n, hn⟩
        exact Or.inr ⟨n, hn.symm⟩
      · rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hba) with ⟨n, hn⟩
        exact Or.inl ⟨n, hn.symm⟩
  tfae_finish

/-- When every forward orbit of `φ : I → I` is infinite, there exist `G` and `u` satisfying
`SatisfiesP2 φ G u` if and only if `orbitLE φ` is a total partial order on `I`. -/
theorem exists_satisfiesP2_iff_totalOrder_of_forall_infinite {I : Type*} {φ : I → I}
    (hinf : ∀ a : I, (forwardOrbit φ a).Infinite) :
    (∃ (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I),
      SatisfiesP2 φ G u) ↔
      IsPartialOrder I (orbitLE φ) ∧ Std.Total (orbitLE φ) :=
  (exists_satisfiesP2_tfae_of_forall_infinite hinf).out 1 7

private lemma nat_succ_iterate (k a : ℕ) : (Nat.succ^[k]) a = a + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.succ_eq_add_one, add_assoc]

private lemma forwardOrbit_succ_infinite (a : ℕ) : (forwardOrbit Nat.succ a).Infinite := by
  refine (forwardOrbit_infinite_iff_injective Nat.succ a).mpr fun m n hmn ↦ ?_
  dsimp only at hmn
  rw [nat_succ_iterate, nat_succ_iterate] at hmn
  omega

/-- Positive non-degenerate witness: on `(ℕ, Nat.succ)`, every forward orbit is infinite and
`orbitLE Nat.succ` is a total partial order on `ℕ`. -/
theorem isTotalOrder_orbitLE_succ :
    (∀ a : ℕ, (forwardOrbit Nat.succ a).Infinite) ∧
      IsPartialOrder ℕ (orbitLE Nat.succ) ∧ Std.Total (orbitLE Nat.succ) := by
  refine ⟨forwardOrbit_succ_infinite,
    isPartialOrder_orbitLE_of_forall_infinite forwardOrbit_succ_infinite, ⟨fun a b ↦ ?_⟩⟩
  rcases le_total a b with hab | hba
  · exact Or.inl (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr
      ⟨b - a, by rw [nat_succ_iterate, Nat.add_sub_cancel' hab]⟩))
  · exact Or.inr (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr
      ⟨a - b, by rw [nat_succ_iterate, Nat.add_sub_cancel' hba]⟩))

private lemma sum_succ_iterate_inl (k a : ℕ) :
    ((Sum.map Nat.succ Nat.succ)^[k]) (Sum.inl a : ℕ ⊕ ℕ) = Sum.inl (a + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Sum.map_inl, Nat.succ_eq_add_one, add_assoc]

private lemma sum_succ_iterate_inr (k a : ℕ) :
    ((Sum.map Nat.succ Nat.succ)^[k]) (Sum.inr a : ℕ ⊕ ℕ) = Sum.inr (a + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Sum.map_inr, Nat.succ_eq_add_one, add_assoc]

/-- Negative non-degenerate witness: on `(ℕ ⊕ ℕ, Sum.map Nat.succ Nat.succ)`, every forward orbit
is infinite yet no `(G, u)` satisfies `SatisfiesP2`. -/
theorem not_exists_satisfiesP2_sum_succ :
    (∀ a : ℕ ⊕ ℕ, (forwardOrbit (Sum.map Nat.succ Nat.succ) a).Infinite) ∧
      ¬ ∃ (G : NonemptyFinset (ℕ ⊕ ℕ) → NonemptyFinset (ℕ ⊕ ℕ))
          (u : NonemptyFinset (ℕ ⊕ ℕ) → ℕ ⊕ ℕ),
        SatisfiesP2 (Sum.map Nat.succ Nat.succ) G u := by
  have hall : ∀ a : ℕ ⊕ ℕ, (forwardOrbit (Sum.map Nat.succ Nat.succ) a).Infinite := by
    rintro (a | a)
    · refine (forwardOrbit_infinite_iff_injective _ _).mpr fun m n hmn ↦ ?_
      dsimp only at hmn
      rw [sum_succ_iterate_inl, sum_succ_iterate_inl] at hmn
      injection hmn with hmn'; omega
    · refine (forwardOrbit_infinite_iff_injective _ _).mpr fun m n hmn ↦ ?_
      dsimp only at hmn
      rw [sum_succ_iterate_inr, sum_succ_iterate_inr] at hmn
      injection hmn with hmn'; omega
  refine ⟨hall, fun hex ↦ ?_⟩
  have htot := ((exists_satisfiesP2_iff_totalOrder_of_forall_infinite hall).mp hex).2
  rcases htot.total (Sum.inl 0) (Sum.inr 0) with hlr | hrl
  · rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hlr) with ⟨k, hk⟩
    rw [sum_succ_iterate_inl] at hk; exact Sum.inl_ne_inr hk
  · rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp hrl) with ⟨k, hk⟩
    rw [sum_succ_iterate_inr] at hk; exact Sum.inr_ne_inl hk

end InfiniteOrbitsP2Equiv

section GeneralP2Equiv

/-- The set `I_φ^inf` of points in `I` whose forward orbit under `φ` is infinite. -/
def infiniteOrbitSet {I : Type*} (φ : I → I) : Set I :=
  {a | (forwardOrbit φ a).Infinite}

/-- Definitional unfolding of `infiniteOrbitSet`. -/
lemma infiniteOrbitSet_def {I : Type*} (φ : I → I) :
    infiniteOrbitSet φ = {a | (forwardOrbit φ a).Infinite} := by
  rfl

/-- Membership characterization for `infiniteOrbitSet`. -/
@[simp, grind =]
lemma mem_infiniteOrbitSet_iff {I : Type*} {φ : I → I} {a : I} :
    a ∈ infiniteOrbitSet φ ↔ (forwardOrbit φ a).Infinite := by
  rfl

/-- The set `I_φ^fin` of points in `I` whose forward orbit under `φ` is finite. -/
def finiteOrbitSet {I : Type*} (φ : I → I) : Set I :=
  {a | (forwardOrbit φ a).Finite}

/-- Definitional unfolding of `finiteOrbitSet`. -/
lemma finiteOrbitSet_def {I : Type*} (φ : I → I) :
    finiteOrbitSet φ = {a | (forwardOrbit φ a).Finite} := by
  rfl

/-- Membership characterization for `finiteOrbitSet`. -/
@[simp, grind =]
lemma mem_finiteOrbitSet_iff {I : Type*} {φ : I → I} {a : I} :
    a ∈ finiteOrbitSet φ ↔ (forwardOrbit φ a).Finite := by
  rfl

/-- `infiniteOrbitSet φ` is forward-invariant under `φ`. -/
theorem mapsTo_infiniteOrbitSet {I : Type*} (φ : I → I) :
    Set.MapsTo φ (infiniteOrbitSet φ) (infiniteOrbitSet φ) := fun _ ha ↦
  forwardOrbit_infinite_of_mem ha (mem_forwardOrbit_iff.mpr ⟨1, Function.iterate_one φ ▸ rfl⟩)

/-- `finiteOrbitSet φ` is forward-invariant under `φ`. -/
theorem mapsTo_finiteOrbitSet {I : Type*} (φ : I → I) :
    Set.MapsTo φ (finiteOrbitSet φ) (finiteOrbitSet φ) := fun a ha ↦
  ha.subset fun _ hx ↦ by
    rcases mem_forwardOrbit_iff.mp hx with ⟨k, rfl⟩
    exact mem_forwardOrbit_iff.mpr ⟨k + 1, Function.iterate_succ_apply φ k a⟩

/-- `infiniteOrbitSet φ` and `finiteOrbitSet φ` are disjoint. -/
theorem disjoint_infiniteOrbitSet_finiteOrbitSet {I : Type*} (φ : I → I) :
    Disjoint (infiniteOrbitSet φ) (finiteOrbitSet φ) :=
  Set.disjoint_left.mpr fun _ hinf hfin ↦ hinf hfin

/-- `infiniteOrbitSet φ` and `finiteOrbitSet φ` cover `Set.univ`. -/
theorem infiniteOrbitSet_union_finiteOrbitSet {I : Type*} (φ : I → I) :
    infiniteOrbitSet φ ∪ finiteOrbitSet φ = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ by
    by_cases hfin : (forwardOrbit φ a).Finite
    · exact Or.inr hfin
    · exact Or.inl hfin

private lemma restrict_infiniteOrbitSet_iterate {I : Type*} (φ : I → I)
    (a : infiniteOrbitSet φ) :
    ∀ k : ℕ, ((((mapsTo_infiniteOrbitSet φ).restrict φ _ _)^[k]) a).1 = (φ^[k]) a.1
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg φ (restrict_infiniteOrbitSet_iterate φ a k)

private lemma orbitLE_restrict_infiniteOrbitSet_iff {I : Type*} (φ : I → I)
    (a b : infiniteOrbitSet φ) :
    orbitLE ((mapsTo_infiniteOrbitSet φ).restrict φ _ _) a b ↔ orbitLE φ a.1 b.1 := by
  simp only [orbitLE_iff, mem_forwardOrbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← restrict_infiniteOrbitSet_iterate φ a k, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by rw [restrict_infiniteOrbitSet_iterate φ a k, hk])⟩

private lemma forwardOrbit_restrict_infiniteOrbitSet_infinite {I : Type*} (φ : I → I)
    (a : infiniteOrbitSet φ) :
    (forwardOrbit ((mapsTo_infiniteOrbitSet φ).restrict φ _ _) a).Infinite := by
  refine (forwardOrbit_infinite_iff_injective _ a).mpr fun m n hmn ↦ ?_
  have hval : (φ^[m]) a.1 = (φ^[n]) a.1 := by
    rw [← restrict_infiniteOrbitSet_iterate φ a m, ← restrict_infiniteOrbitSet_iterate φ a n]
    exact congrArg Subtype.val hmn
  exact (forwardOrbit_infinite_iff_injective φ a.1).mp a.2 hval

/-- The restriction of `orbitLE φ` to `infiniteOrbitSet φ` is always a partial order. -/
theorem isPartialOrder_orbitLE_infiniteOrbitSet {I : Type*} (φ : I → I) :
    IsPartialOrder (infiniteOrbitSet φ) (fun a b ↦ orbitLE φ a.1 b.1) := by
  let φ' := (mapsTo_infiniteOrbitSet φ).restrict φ _ _
  have hpo' : IsPartialOrder (infiniteOrbitSet φ) (orbitLE φ') :=
    isPartialOrder_orbitLE_of_forall_infinite (forwardOrbit_restrict_infiniteOrbitSet_infinite φ)
  exact
    { refl := fun a ↦ (orbitLE_restrict_infiniteOrbitSet_iff φ a a).mp (hpo'.refl a)
      trans := fun a b c hab hbc ↦
        (orbitLE_restrict_infiniteOrbitSet_iff φ a c).mp
          (hpo'.trans a b c ((orbitLE_restrict_infiniteOrbitSet_iff φ a b).mpr hab)
            ((orbitLE_restrict_infiniteOrbitSet_iff φ b c).mpr hbc))
      antisymm := fun a b hab hba ↦
        hpo'.antisymm a b ((orbitLE_restrict_infiniteOrbitSet_iff φ a b).mpr hab)
          ((orbitLE_restrict_infiniteOrbitSet_iff φ b a).mpr hba) }

/-- For an arbitrary self-map `φ : I → I`, there exist `G` and `u` satisfying `SatisfiesP2 φ G u`
if and only if the restriction of `orbitLE φ` to `infiniteOrbitSet φ` is a total partial order. -/
theorem exists_satisfiesP2_iff_totalOrder_infiniteOrbitSet {I : Type*} (φ : I → I) :
    (∃ (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I),
      SatisfiesP2 φ G u) ↔
      IsPartialOrder (infiniteOrbitSet φ) (fun a b ↦ orbitLE φ a.1 b.1) ∧
        Std.Total (fun a b : infiniteOrbitSet φ ↦ orbitLE φ a.1 b.1) := by
  classical
  constructor
  · rintro ⟨G, u, hP2⟩
    refine ⟨isPartialOrder_orbitLE_infiniteOrbitSet φ, ⟨fun a b ↦ ?_⟩⟩
    let s : NonemptyFinset I := NonemptyFinset.pair a.1 b.1
    have hu_mem : u s ∈ s.1 := (satisfiesP2_iff.mp hP2 s).1
    have hsG : s.1 ⊆ (G s).1 := (satisfiesP2_iff.mp hP2 s).2.1
    have hua : u s ∈ forwardOrbit φ a.1 :=
      (mem_forwardOrbit_of_satisfiesP1_of_infinite hP2.satisfiesP1
        (hsG (NonemptyFinset.mem_pair_iff.mpr (Or.inl rfl))) a.2).1
    have hub : u s ∈ forwardOrbit φ b.1 :=
      (mem_forwardOrbit_of_satisfiesP1_of_infinite hP2.satisfiesP1
        (hsG (NonemptyFinset.mem_pair_iff.mpr (Or.inr rfl))) b.2).1
    rcases NonemptyFinset.mem_pair_iff.mp hu_mem with hEq | hEq
    · exact Or.inr (orbitLE_iff.mpr (hEq ▸ hub))
    · exact Or.inl (orbitLE_iff.mpr (hEq ▸ hua))
  · rintro ⟨_, htot⟩
    let φ' := (mapsTo_infiniteOrbitSet φ).restrict φ _ _
    have hinf' := forwardOrbit_restrict_infiniteOrbitSet_infinite φ
    have htot' : Std.Total (orbitLE φ') := ⟨fun a b ↦ by
      rcases htot.total a b with hab | hba
      · exact Or.inl ((orbitLE_restrict_infiniteOrbitSet_iff φ a b).mpr hab)
      · exact Or.inr ((orbitLE_restrict_infiniteOrbitSet_iff φ b a).mpr hba)⟩
    obtain ⟨G', u', hP2'⟩ :=
      (exists_satisfiesP2_iff_totalOrder_of_forall_infinite hinf').mpr
        ⟨isPartialOrder_orbitLE_of_forall_infinite hinf', htot'⟩
    have hex : ∀ s : NonemptyFinset I, ∃ (gs : NonemptyFinset I) (us : I),
        us ∈ s.1 ∧ s.1 ⊆ gs.1 ∧ Set.MapsTo φ ((gs.1 : Set I) \ {us}) gs.1 := by
      intro s
      let sInf : Finset (infiniteOrbitSet φ) := s.1.subtype (· ∈ infiniteOrbitSet φ)
      let sFin : Finset I := s.1.filter (fun x ↦ (forwardOrbit φ x).Finite)
      have hfin_orb : (⋃ a ∈ sFin, forwardOrbit φ a).Finite :=
        sFin.finite_toSet.biUnion fun a ha ↦ (Finset.mem_filter.mp ha).2
      by_cases hsInf : sInf.Nonempty
      · let t : NonemptyFinset (infiniteOrbitSet φ) := ⟨sInf, hsInf⟩
        let us : I := (u' t).1
        let S : Set I :=
          (Subtype.val '' ((G' t).1 : Set (infiniteOrbitSet φ))) ∪
            (⋃ a ∈ sFin, forwardOrbit φ a)
        have hS_fin : S.Finite := ((G' t).1.finite_toSet.image Subtype.val).union hfin_orb
        have hus_in_s : us ∈ s.1 := Finset.mem_subtype.mp (satisfiesP2_iff.mp hP2' t).1
        have hs_sub : (s.1 : Set I) ⊆ S := by
          intro x hxs
          by_cases hxinf : (forwardOrbit φ x).Infinite
          · exact Or.inl ⟨⟨x, hxinf⟩, Finset.mem_coe.mpr
              ((satisfiesP2_iff.mp hP2' t).2.1 (Finset.mem_subtype.mpr hxs)), rfl⟩
          · exact Or.inr (Set.mem_biUnion
              (Finset.mem_filter.mpr ⟨hxs, Set.not_infinite.mp hxinf⟩)
              (mem_forwardOrbit_self φ x))
        let gs : NonemptyFinset I :=
          ⟨hS_fin.toFinset, ⟨us, hS_fin.mem_toFinset.mpr (hs_sub hus_in_s)⟩⟩
        refine ⟨gs, us, hus_in_s, fun x hx ↦ hS_fin.mem_toFinset.mpr (hs_sub hx), ?_⟩
        rw [Set.Finite.coe_toFinset]
        rintro x ⟨hxS, hxne⟩
        rcases hxS with ⟨y, hyG', rfl⟩ | hxFin
        · have hyne : y ≠ u' t := fun heq ↦ hxne (by rw [Set.mem_singleton_iff, heq])
          exact Or.inl ⟨φ' y, (satisfiesP2_iff.mp hP2' t).2.2 ⟨hyG', hyne⟩, rfl⟩
        · rcases Set.mem_iUnion₂.mp hxFin with ⟨a, ha, hxa⟩
          exact Or.inr (Set.mem_biUnion ha (mapsTo_forwardOrbit φ a hxa))
      · rw [Finset.not_nonempty_iff_eq_empty] at hsInf
        let S : Set I := ⋃ a ∈ sFin, forwardOrbit φ a
        have hs_sub : (s.1 : Set I) ⊆ S := by
          intro x hxs
          have hxfin : (forwardOrbit φ x).Finite := by
            by_contra hxinf
            have hxmem : (⟨x, hxinf⟩ : infiniteOrbitSet φ) ∈ sInf := Finset.mem_subtype.mpr hxs
            rw [hsInf] at hxmem; exact Finset.notMem_empty _ hxmem
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxs, hxfin⟩) (mem_forwardOrbit_self φ x)
        let us : I := s.2.choose
        let gs : NonemptyFinset I :=
          ⟨hfin_orb.toFinset, ⟨us, hfin_orb.mem_toFinset.mpr (hs_sub s.2.choose_spec)⟩⟩
        refine ⟨gs, us, s.2.choose_spec, fun x hx ↦ hfin_orb.mem_toFinset.mpr (hs_sub hx), ?_⟩
        rw [Set.Finite.coe_toFinset]
        rintro x ⟨hxS, _⟩
        rcases Set.mem_iUnion₂.mp hxS with ⟨a, ha, hxa⟩
        exact Set.mem_biUnion ha (mapsTo_forwardOrbit φ a hxa)
    exact ⟨fun s ↦ (hex s).choose, fun s ↦ (hex s).choose_spec.choose,
      satisfiesP2_iff.mpr fun s ↦ (hex s).choose_spec.choose_spec⟩

/-- Concrete mixed-orbit map on `ℕ ⊕ Fin 2` acting as `Nat.succ` on `ℕ` (infinite orbits) and as
`finTwoSwap` on `Fin 2` (finite period-`2` orbit). -/
def mixedOrbitMap : ℕ ⊕ Fin 2 → ℕ ⊕ Fin 2 :=
  Sum.map Nat.succ finTwoSwap

/-- Definitional unfolding of `mixedOrbitMap`. -/
lemma mixedOrbitMap_def :
    mixedOrbitMap = Sum.map Nat.succ finTwoSwap := by
  rfl

/-- Evaluation of `mixedOrbitMap` on `Sum.inl n`. -/
@[simp, grind =]
lemma mixedOrbitMap_inl (n : ℕ) : mixedOrbitMap (Sum.inl n) = Sum.inl (n + 1) := by
  rfl

/-- Evaluation of `mixedOrbitMap` on `Sum.inr i`. -/
@[simp, grind =]
lemma mixedOrbitMap_inr (i : Fin 2) : mixedOrbitMap (Sum.inr i) = Sum.inr (finTwoSwap i) := by
  rfl

private lemma mixedOrbitMap_iterate_inl (k n : ℕ) :
    (mixedOrbitMap^[k]) (Sum.inl n) = Sum.inl (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, mixedOrbitMap_inl, add_assoc]

private lemma mixedOrbitMap_iterate_inr (k : ℕ) (i : Fin 2) :
    (mixedOrbitMap^[k]) (Sum.inr i) = Sum.inr ((finTwoSwap^[k]) i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mixedOrbitMap_inr]

/-- Concrete mixed-orbit witness: `mixedOrbitMap` has both infinite and finite forward orbits,
yet admits `(G, u)` satisfying `SatisfiesP2`. -/
theorem exists_satisfiesP2_mixedOrbitMap :
    (infiniteOrbitSet mixedOrbitMap).Nonempty ∧
      (finiteOrbitSet mixedOrbitMap).Nonempty ∧
      ∃ (G : NonemptyFinset (ℕ ⊕ Fin 2) → NonemptyFinset (ℕ ⊕ Fin 2))
        (u : NonemptyFinset (ℕ ⊕ Fin 2) → ℕ ⊕ Fin 2),
        SatisfiesP2 mixedOrbitMap G u := by
  have hinl_inf : ∀ n : ℕ, (forwardOrbit mixedOrbitMap (Sum.inl n)).Infinite := fun n ↦
    (forwardOrbit_infinite_iff_injective mixedOrbitMap (Sum.inl n)).mpr fun j k hjk ↦ by
      dsimp only at hjk
      rw [mixedOrbitMap_iterate_inl, mixedOrbitMap_iterate_inl] at hjk
      injection hjk with hjk'; omega
  have hinr_fin : ∀ i : Fin 2, (forwardOrbit mixedOrbitMap (Sum.inr i)).Finite := fun i ↦
    (Set.toFinite (Set.range (Sum.inr : Fin 2 → ℕ ⊕ Fin 2))).subset fun x hx ↦ by
      rcases mem_forwardOrbit_iff.mp hx with ⟨k, rfl⟩
      exact ⟨(finTwoSwap^[k]) i, (mixedOrbitMap_iterate_inr k i).symm⟩
  refine ⟨⟨Sum.inl 0, hinl_inf 0⟩, ⟨Sum.inr 0, hinr_fin 0⟩, ?_⟩
  rw [exists_satisfiesP2_iff_totalOrder_infiniteOrbitSet]
  refine ⟨isPartialOrder_orbitLE_infiniteOrbitSet mixedOrbitMap, ⟨fun a b ↦ ?_⟩⟩
  rcases a with ⟨m | i, ha⟩
  · rcases b with ⟨n | j, hb⟩
    · rcases le_total m n with hmn | hnm
      · exact Or.inl (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr
          ⟨n - m, by rw [mixedOrbitMap_iterate_inl, Nat.add_sub_cancel' hmn]⟩))
      · exact Or.inr (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr
          ⟨m - n, by rw [mixedOrbitMap_iterate_inl, Nat.add_sub_cancel' hnm]⟩))
    · exact (hb (hinr_fin j)).elim
  · exact (ha (hinr_fin i)).elim

end GeneralP2Equiv

section FullOrbitAndCofiniteCharac

/-- If some forward orbit of `φ : I → I` equals `Set.univ`, then `orbitLE φ` is a total
preorder on `I`. -/
theorem isTotal_orbitLE_of_forwardOrbit_eq_univ {I : Type*} {φ : I → I}
    (h : ∃ a : I, forwardOrbit φ a = Set.univ) :
    IsPreorder I (orbitLE φ) ∧ Std.Total (orbitLE φ) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨isPreorder_orbitLE φ, ⟨fun x y ↦ ?_⟩⟩
  rcases mem_forwardOrbit_iff.mp (ha ▸ Set.mem_univ x) with ⟨n, rfl⟩
  rcases mem_forwardOrbit_iff.mp (ha ▸ Set.mem_univ y) with ⟨m, rfl⟩
  rcases le_total m n with hmn | hnm
  · exact Or.inr (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr
      ⟨n - m, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]⟩))
  · exact Or.inl (orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr
      ⟨m - n, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnm]⟩))

/-- On an infinite type `I`, if some forward orbit of `φ : I → I` equals `Set.univ`, then
`orbitLE φ` is a total partial order on `I`. -/
theorem isTotalOrder_orbitLE_of_forwardOrbit_eq_univ {I : Type*} [Infinite I] {φ : I → I}
    (h : ∃ a : I, forwardOrbit φ a = Set.univ) :
    IsPartialOrder I (orbitLE φ) ∧ Std.Total (orbitLE φ) := by
  obtain ⟨a, ha⟩ := h
  have hall_inf : ∀ b : I, (forwardOrbit φ b).Infinite := fun b ↦
    Set.infinite_of_finite_compl (forall_forwardOrbit_cofinite_of_forwardOrbit_eq_univ ha b)
  exact ⟨isPartialOrder_orbitLE_of_forall_infinite hall_inf,
    (isTotal_orbitLE_of_forwardOrbit_eq_univ ⟨a, ha⟩).2⟩

/-- Four-way equivalence characterizing the joint existence of a cofinite forward orbit and a
`P₂`-assignment when every forward orbit of `φ : I → I` is infinite. -/
theorem exists_cofinite_and_satisfiesP2_tfae {I : Type*} {φ : I → I}
    (hinf : ∀ a : I, (forwardOrbit φ a).Infinite) :
    List.TFAE
      [ (∃ a : I, (forwardOrbit φ a)ᶜ.Finite) ∧
          (∃ (G : NonemptyFinset I → NonemptyFinset I) (u : NonemptyFinset I → I),
            SatisfiesP2 φ G u),
        (∃ a : I, (forwardOrbit φ a)ᶜ.Finite) ∧
          (IsPartialOrder I (orbitLE φ) ∧ Std.Total (orbitLE φ)),
        ∃ α : ℕ ≃ I, ∀ m n : ℕ, m ≤ n → orbitLE φ (α m) (α n),
        ∃ a : I, forwardOrbit φ a = Set.univ ] := by
  classical
  tfae_have 1 ↔ 2 :=
    and_congr_right fun _ ↦ exists_satisfiesP2_iff_totalOrder_of_forall_infinite hinf
  tfae_have 4 → 3 := by
    rintro ⟨a, ha⟩
    have hinj := (forwardOrbit_infinite_iff_injective φ a).mp (hinf a)
    have hsurj : Function.Surjective (fun n : ℕ ↦ (φ^[n]) a) :=
      fun y ↦ mem_forwardOrbit_iff.mp (ha ▸ Set.mem_univ y)
    let α : ℕ ≃ I := Equiv.ofBijective (fun n : ℕ ↦ (φ^[n]) a) ⟨hinj, hsurj⟩
    refine ⟨α, fun m n hmn ↦ orbitLE_iff.mpr (mem_forwardOrbit_iff.mpr ⟨n - m, ?_⟩)⟩
    change (φ^[n - m]) ((φ^[m]) a) = (φ^[n]) a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
  tfae_have 3 → 4 := by
    rintro ⟨α, hmono⟩
    have hstep : ∀ n : ℕ, α (n + 1) = φ (α n) := by
      intro n
      rcases mem_forwardOrbit_iff.mp
        (orbitLE_iff.mp (hmono n (n + 1) (Nat.le_succ n))) with ⟨l, hl⟩
      have hl1 : l = 1 := by
        rcases Nat.eq_zero_or_pos l with rfl | hl_pos
        · rw [Function.iterate_zero_apply] at hl
          exact (Nat.ne_of_lt (Nat.lt_succ_self n) (α.injective hl)).elim
        · by_contra hl_ne
          have hl2 : 2 ≤ l := by omega
          let m : ℕ := α.symm (φ (α n))
          have hm_eq : α m = φ (α n) := α.apply_symm_apply (φ (α n))
          rcases le_or_gt (n + 1) m with hge | hlt
          · rcases mem_forwardOrbit_iff.mp (orbitLE_iff.mp (hmono (n + 1) m hge)) with ⟨u, hu⟩
            have hcycle : (φ^[u + (l - 1)]) (φ (α n)) = (φ^[0]) (φ (α n)) := by
              rw [Function.iterate_add_apply, ← Function.iterate_succ_apply φ (l - 1) (α n),
                Nat.succ_eq_add_one, Nat.sub_add_cancel hl_pos, hl, hu, hm_eq,
                Function.iterate_zero_apply]
            have h0 :=
              (forwardOrbit_infinite_iff_injective φ (φ (α n))).mp (hinf (φ (α n))) hcycle
            omega
          · rcases mem_forwardOrbit_iff.mp
              (orbitLE_iff.mp (hmono m n (Nat.lt_succ_iff.mp hlt))) with ⟨u, hu⟩
            have hcycle : (φ^[u + 1]) (α n) = (φ^[0]) (α n) := by
              rw [Function.iterate_succ_apply, ← hm_eq, hu, Function.iterate_zero_apply]
            exact Nat.succ_ne_zero u
              ((forwardOrbit_infinite_iff_injective φ (α n)).mp (hinf (α n)) hcycle)
      rw [← hl, hl1, Function.iterate_one]
    have hiter : ∀ n : ℕ, (φ^[n]) (α 0) = α n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hstep n]
    exact ⟨α 0, Set.eq_univ_of_forall fun y ↦
      mem_forwardOrbit_iff.mpr ⟨α.symm y, by rw [hiter, α.apply_symm_apply]⟩⟩
  tfae_have 4 → 2 := fun ⟨a, ha⟩ ↦
    ⟨⟨a, by rw [ha, Set.compl_univ]; exact Set.finite_empty⟩,
      isPartialOrder_orbitLE_of_forall_infinite hinf,
      (isTotal_orbitLE_of_forwardOrbit_eq_univ ⟨a, ha⟩).2⟩
  tfae_have 2 → 4 := by
    rintro ⟨⟨a, ha_cof⟩, _, htot⟩
    have hall_cof : ∀ x : I, (forwardOrbit φ x)ᶜ.Finite := fun x ↦
      forwardOrbit_cofinite_of_cofinite_of_infinite ha_cof (hinf x)
    have hex_card : ∃ k : ℕ, ∃ b : I, (forwardOrbit φ b)ᶜ.ncard = k :=
      ⟨(forwardOrbit φ a)ᶜ.ncard, a, rfl⟩
    obtain ⟨b, hb_card⟩ := Nat.find_spec hex_card
    refine ⟨b, ?_⟩
    by_contra hne
    obtain ⟨c, hc_not⟩ := Set.nonempty_compl.mpr hne
    have hbc : b ∈ forwardOrbit φ c := by
      rcases htot.total c b with hcb | hbc'
      · exact orbitLE_iff.mp hcb
      · exact (hc_not (orbitLE_iff.mp hbc')).elim
    have horb_sub : forwardOrbit φ b ⊆ forwardOrbit φ c := fun y hy ↦
      orbitLE_iff.mp
        ((isPreorder_orbitLE φ).trans c b y (orbitLE_iff.mpr hbc) (orbitLE_iff.mpr hy))
    have hcompl_ssub : (forwardOrbit φ c)ᶜ ⊂ (forwardOrbit φ b)ᶜ :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr horb_sub, fun heq ↦
        (heq ▸ hc_not) (mem_forwardOrbit_self φ c)⟩
    have hlt := Set.ncard_lt_ncard hcompl_ssub (hall_cof b)
    have hmin := Nat.find_min' hex_card ⟨c, rfl⟩
    omega
  tfae_finish

/-- Given a basepoint `a : I` and a nonempty finite set `s : NonemptyFinset I`, the maximum
minimal hitting time `max {orbitHitTime φ a x | x ∈ s.1}`. -/
noncomputable def orbitMaxIndex {I : Type*} (φ : I → I) (a : I) (s : NonemptyFinset I) : ℕ :=
  (s.1.image (orbitHitTime φ a)).max' (s.2.image (orbitHitTime φ a))

/-- Definitional unfolding of `orbitMaxIndex`. -/
lemma orbitMaxIndex_def {I : Type*} (φ : I → I) (a : I) (s : NonemptyFinset I) :
    orbitMaxIndex φ a s =
      (s.1.image (orbitHitTime φ a)).max' (s.2.image (orbitHitTime φ a)) := by
  rfl

/-- Given a basepoint `a : I` and a nonempty finite set `s : NonemptyFinset I`, the iterate
`(φ^[orbitMaxIndex φ a s]) a`. -/
noncomputable def orbitMaxPoint {I : Type*} (φ : I → I) (a : I) (s : NonemptyFinset I) : I :=
  (φ^[orbitMaxIndex φ a s]) a

/-- Definitional unfolding of `orbitMaxPoint`. -/
lemma orbitMaxPoint_def {I : Type*} (φ : I → I) (a : I) (s : NonemptyFinset I) :
    orbitMaxPoint φ a s = (φ^[orbitMaxIndex φ a s]) a := by
  rfl

/-- Given a basepoint `a : I` and a nonempty finite set `s : NonemptyFinset I`, the finite orbit
prefix `{a, φ a, …, (φ^[orbitMaxIndex φ a s]) a}`. -/
noncomputable def orbitMaxSuperset {I : Type*} (φ : I → I) (a : I) (s : NonemptyFinset I) :
    NonemptyFinset I :=
  NonemptyFinset.iterateRange φ a (orbitMaxIndex φ a s)

/-- Definitional unfolding of `orbitMaxSuperset`. -/
lemma orbitMaxSuperset_def {I : Type*} (φ : I → I) (a : I) (s : NonemptyFinset I) :
    orbitMaxSuperset φ a s = NonemptyFinset.iterateRange φ a (orbitMaxIndex φ a s) := by
  rfl

private lemma orbitHitTime_iterate_eq_of_infinite {I : Type*} {φ : I → I} {a : I}
    (hainf : (forwardOrbit φ a).Infinite) (k : ℕ) :
    orbitHitTime φ a ((φ^[k]) a) = k :=
  (forwardOrbit_infinite_iff_injective φ a).mp hainf
    (iterate_orbitHitTime (iterate_mem_forwardOrbit φ a k))

/-- On an infinite type `I` with `forwardOrbit φ a = Set.univ`, `orbitMaxIndex φ a s` is the
greatest element of `{k : ℕ | (φ^[k]) a ∈ s.1}`. -/
theorem isGreatest_orbitMaxIndex {I : Type*} [Infinite I] {φ : I → I} {a : I}
    (ha : forwardOrbit φ a = Set.univ) (s : NonemptyFinset I) :
    IsGreatest {k : ℕ | (φ^[k]) a ∈ s.1} (orbitMaxIndex φ a s) := by
  have hainf : (forwardOrbit φ a).Infinite := ha ▸ Set.infinite_univ
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.max'_mem _ (s.2.image (orbitHitTime φ a))) with
      ⟨x, hx_s, hx_eq⟩
    change (φ^[orbitMaxIndex φ a s]) a ∈ s.1
    rw [orbitMaxIndex_def, ← hx_eq, iterate_orbitHitTime (ha ▸ Set.mem_univ x)]
    exact hx_s
  · rw [← orbitHitTime_iterate_eq_of_infinite hainf k, orbitMaxIndex_def]
    exact Finset.le_max' (s.1.image (orbitHitTime φ a)) _
      (Finset.mem_image_of_mem (orbitHitTime φ a) hk)

/-- Explicit `P₂`-construction from a full forward orbit on any type `I`: assigning
`G s = orbitMaxSuperset φ a s` and `u s = orbitMaxPoint φ a s` satisfies `SatisfiesP2 φ G u`. -/
theorem satisfiesP2_of_forwardOrbit_eq_univ_explicit {I : Type*}
    {φ : I → I} {a : I} (ha : forwardOrbit φ a = Set.univ) :
    SatisfiesP2 φ (orbitMaxSuperset φ a) (orbitMaxPoint φ a) := by
  refine satisfiesP2_iff.mpr fun s ↦ ⟨?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp (Finset.max'_mem _ (s.2.image (orbitHitTime φ a))) with
      ⟨x, hx_s, hx_eq⟩
    rw [orbitMaxPoint_def, orbitMaxIndex_def, ← hx_eq, iterate_orbitHitTime (ha ▸ Set.mem_univ x)]
    exact hx_s
  · intro x hx
    rw [orbitMaxSuperset_def, NonemptyFinset.mem_iterateRange_iff]
    refine ⟨orbitHitTime φ a x, ?_, iterate_orbitHitTime (ha ▸ Set.mem_univ x)⟩
    rw [orbitMaxIndex_def]
    exact Finset.le_max' (s.1.image (orbitHitTime φ a)) (orbitHitTime φ a x)
      (Finset.mem_image_of_mem (orbitHitTime φ a) hx)
  · rintro x ⟨hxG, hxne⟩
    rw [Finset.mem_coe, orbitMaxSuperset_def, NonemptyFinset.mem_iterateRange_iff] at hxG ⊢
    rcases hxG with ⟨k, hk_le, rfl⟩
    have hk_ne : k ≠ orbitMaxIndex φ a s := fun heq ↦
      hxne (by rw [Set.mem_singleton_iff, orbitMaxPoint_def, heq])
    exact ⟨k + 1, Nat.succ_le_of_lt (lt_of_le_of_ne hk_le hk_ne),
      Function.iterate_succ_apply' φ k a⟩

/-- Any conjugate `n ↦ α (α.symm n + 1)` of `Nat.succ` by an equivalence `α : ℕ ≃ ℕ` has full
forward orbit starting from `α 0`. -/
theorem forwardOrbit_conj_succ_eq_univ (α : ℕ ≃ ℕ) :
    forwardOrbit (fun n ↦ α (α.symm n + 1)) (α 0) = Set.univ := by
  let φ : ℕ → ℕ := fun n ↦ α (α.symm n + 1)
  have hiter : ∀ k : ℕ, (φ^[k]) (α 0) = α k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change α (α.symm (α k) + 1) = α (k + 1)
      rw [α.symm_apply_apply]
  exact Set.eq_univ_of_forall fun n ↦
    mem_forwardOrbit_iff.mpr ⟨α.symm n, by rw [hiter, α.apply_symm_apply]⟩

/-- The alternating-parity shift on `ℕ` sending `0 ↦ 2`, `2i + 1 ↦ 2i + 4`, and
`2i + 2 ↦ 2i + 1`. -/
def altParityShift (n : ℕ) : ℕ :=
  if n = 0 then 2 else if n % 2 = 1 then n + 3 else n - 1

/-- Definitional unfolding of `altParityShift`. -/
lemma altParityShift_def (n : ℕ) :
    altParityShift n = if n = 0 then 2 else if n % 2 = 1 then n + 3 else n - 1 := by
  rfl

/-- Evaluation of `altParityShift` at `0`. -/
@[simp, grind =]
lemma altParityShift_zero : altParityShift 0 = 2 := by
  rfl

/-- Evaluation of `altParityShift` on odd inputs `2 * i + 1`. -/
@[simp]
lemma altParityShift_two_mul_add_one (i : ℕ) :
    altParityShift (2 * i + 1) = 2 * i + 4 := by
  rw [altParityShift_def, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]

/-- Evaluation of `altParityShift` on positive even inputs `2 * i + 2`. -/
@[simp]
lemma altParityShift_two_mul_add_two (i : ℕ) :
    altParityShift (2 * i + 2) = 2 * i + 1 := by
  rw [altParityShift_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  omega

private lemma altParityShift_iterate_pair (i : ℕ) :
    (altParityShift^[2 * i + 1]) 0 = 2 * i + 2 ∧
      (altParityShift^[2 * i + 2]) 0 = 2 * i + 1 := by
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    change altParityShift (altParityShift 0) = 1
    simp only [altParityShift_zero]
    exact altParityShift_two_mul_add_two 0
  | succ i ih =>
    have h1 : (altParityShift^[2 * (i + 1) + 1]) 0 = 2 * (i + 1) + 2 := by
      have hidx : 2 * (i + 1) + 1 = (2 * i + 2) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply', ih.2, altParityShift_two_mul_add_one]
      omega
    have h2 : (altParityShift^[2 * (i + 1) + 2]) 0 = 2 * (i + 1) + 1 := by
      have hidx : 2 * (i + 1) + 2 = (2 * (i + 1) + 1) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply', h1, altParityShift_two_mul_add_two]
    exact ⟨h1, h2⟩

/-- The forward orbit of `0` under `altParityShift` is all of `ℕ`. -/
theorem forwardOrbit_altParityShift_zero_eq_univ :
    forwardOrbit altParityShift 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact mem_forwardOrbit_self altParityShift 0
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine mem_forwardOrbit_iff.mpr ⟨2 * (k - 1) + 1, ?_⟩
      rw [(altParityShift_iterate_pair (k - 1)).1]; omega
    · refine mem_forwardOrbit_iff.mpr ⟨2 * k + 2, ?_⟩
      rw [(altParityShift_iterate_pair k).2]; omega

/-- `altParityShift` differs from `Nat.succ`. -/
theorem altParityShift_ne_succ : altParityShift ≠ Nat.succ := by
  intro h
  have h0 := congrFun h 0
  simp at h0

end FullOrbitAndCofiniteCharac

section IrreducibilityPhiGu

private lemma surjOn_of_inj_of_mapsTo_finset {I : Type*} {α : I → I} {s : Finset I}
    (hinj : Function.Injective α) (hmaps : Set.MapsTo α (s : Set I) (s : Set I)) :
    Set.SurjOn α (s : Set I) (s : Set I) := by
  let f : s → s := hmaps.restrict α (s : Set I) (s : Set I)
  have hfinj : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  intro y hy
  obtain ⟨x, hx⟩ := hfsurj ⟨y, hy⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

private lemma exists_pos_iterate_eq_self_of_inj_of_finite_orbit {I : Type*} {α : I → I}
    (hinj : Function.Injective α) {b : I} (hfin : (forwardOrbit α b).Finite) :
    ∃ n : ℕ, 0 < n ∧ (α^[n]) b = b := by
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ (α^[k]) b) := fun h ↦
    ((forwardOrbit_infinite_iff_injective α b).mpr h) hfin
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨p, q, heq, hpq⟩ := hnot_inj
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · refine ⟨q - p, Nat.sub_pos_of_lt hlt, hinj.iterate p ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
  · refine ⟨p - q, Nat.sub_pos_of_lt hgt, hinj.iterate q ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq]

private lemma orbitLE_alpha_iterate_succ {I : Type*} {α β : I → I}
    (hstep : ∀ x : I, orbitLE β (α x) (α (α x))) :
    ∀ (k : ℕ) (x : I), orbitLE β (α x) ((α^[k + 1]) x)
  | 0, x => by rw [Function.iterate_one]; exact (isPreorder_orbitLE β).refl (α x)
  | k + 1, x => by
    have ih := orbitLE_alpha_iterate_succ hstep k x
    have hnext : orbitLE β ((α^[k + 1]) x) ((α^[k + 2]) x) := by
      rw [Function.iterate_succ_apply' α (k + 1) x, Function.iterate_succ_apply' α k x]
      exact hstep ((α^[k]) x)
    exact (isPreorder_orbitLE β).trans _ _ _ ih hnext

/-- Indivisibility of `P₂`-triples for injective factors: if `SatisfiesP2 φ G u`, `φ = β ∘ α`,
every `(G s).1` meets an infinite forward orbit of `β`, and `α` is injective and preserves every
`(G s).1`, then `α = id` and `β = φ`. -/
theorem eq_id_of_satisfiesP2_comp_of_injective {I : Type*} {φ α β : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (hP2 : SatisfiesP2 φ G u) (hcomp : φ = β ∘ α)
    (hinf : ∀ s : NonemptyFinset I, ∃ a ∈ (G s).1, (forwardOrbit β a).Infinite)
    (hinj : Function.Injective α)
    (hmapsα : ∀ s : NonemptyFinset I, Set.MapsTo α (G s).1 (G s).1) :
    α = id ∧ β = φ := by
  let v : NonemptyFinset I → I := fun s ↦ α (u s)
  have hP1β : SatisfiesP1 β G v := by
    refine satisfiesP1_iff.mpr fun s ↦ ?_
    obtain ⟨hus, hsG, hmapsφ⟩ := satisfiesP2_iff.mp hP2 s
    refine ⟨Finset.mem_coe.mp (hmapsα s (Finset.mem_coe.mpr (hsG hus))), hsG, ?_⟩
    rintro y ⟨hyG, hyne⟩
    obtain ⟨x, hxG, hxy⟩ := surjOn_of_inj_of_mapsTo_finset hinj (hmapsα s) hyG
    have hxne : x ≠ u s := fun heq ↦ hyne (by rw [Set.mem_singleton_iff, ← hxy, heq])
    have hφx : φ x ∈ ((G s).1 : Set I) := hmapsφ ⟨hxG, hxne⟩
    rwa [hcomp, Function.comp_apply, hxy] at hφx
  have hv_sing : ∀ b : I, v (NonemptyFinset.singleton b) = α b := fun b ↦ by
    dsimp only [v]
    have hu : u (NonemptyFinset.singleton b) ∈ ({b} : Finset I) := by
      simpa [NonemptyFinset.singleton_val] using
        (satisfiesP2_iff.mp hP2 (NonemptyFinset.singleton b)).1
    rw [Finset.mem_singleton.mp hu]
  have hα_inf : ∀ b : I, (forwardOrbit β (α b)).Infinite := fun b ↦ by
    obtain ⟨a, haG, hainf⟩ := hinf (NonemptyFinset.singleton b)
    have hvs := (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1β haG hainf).2
    rwa [hv_sing b] at hvs
  have hα_per : ∀ b : I, ∃ n : ℕ, 0 < n ∧ (α^[n]) b = b := fun b ↦ by
    let sb := NonemptyFinset.singleton b
    have hbG : b ∈ ((G sb).1 : Set I) :=
      Finset.mem_coe.mpr ((satisfiesP2_iff.mp hP2 sb).2.1 (by simp [sb]))
    have hsub : forwardOrbit α b ⊆ ((G sb).1 : Set I) := fun _ hx ↦ by
      rcases mem_forwardOrbit_iff.mp hx with ⟨k, rfl⟩
      exact (hmapsα sb).iterate k hbG
    exact exists_pos_iterate_eq_self_of_inj_of_finite_orbit hinj
      ((G sb).1.finite_toSet.subset hsub)
  have hβ_inf : ∀ b : I, (forwardOrbit β b).Infinite := fun b ↦ by
    obtain ⟨n, hn, hnb⟩ := hα_per b
    have hstep : α ((α^[n - 1]) b) = b := by
      rw [← Function.iterate_succ_apply' α (n - 1) b, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, hnb]
    exact hstep ▸ hα_inf ((α^[n - 1]) b)
  have hstepβ : ∀ b : I, orbitLE β (α b) (α (α b)) := fun b ↦ by
    let s := NonemptyFinset.singleton (α b)
    have hαbG : α b ∈ (G s).1 :=
      (satisfiesP2_iff.mp hP2 s).2.1 (by simp [s])
    have hmem := (mem_forwardOrbit_of_satisfiesP1_of_infinite hP1β hαbG (hβ_inf (α b))).1
    rw [hv_sing (α b)] at hmem
    exact orbitLE_iff.mpr hmem
  have hpoβ := isPartialOrder_orbitLE_of_forall_infinite hβ_inf
  have hα_id : α = id := by
    funext b
    obtain ⟨n, hn, hnb⟩ := hα_per (α b)
    have hback : orbitLE β (α (α b)) (α b) := by
      have hle := orbitLE_alpha_iterate_succ hstepβ (n - 1) (α b)
      rwa [Nat.sub_add_cancel hn, hnb] at hle
    exact (hinj (hpoβ.antisymm (α b) (α (α b)) (hstepβ b) hback)).symm
  exact ⟨hα_id, by rw [hcomp, hα_id]; rfl⟩

/-- Indivisibility of `P₂`-triples: if `SatisfiesP2 φ G u`, `φ = β ∘ α`, every `(G s).1` meets an
infinite forward orbit of `β`, and `α` is bijective and preserves every `(G s).1`, then `α = id`
and `β = φ`. -/
theorem eq_id_of_satisfiesP2_comp {I : Type*} {φ α β : I → I}
    {G : NonemptyFinset I → NonemptyFinset I} {u : NonemptyFinset I → I}
    (hP2 : SatisfiesP2 φ G u) (hcomp : φ = β ∘ α)
    (hinf : ∀ s : NonemptyFinset I, ∃ a ∈ (G s).1, (forwardOrbit β a).Infinite)
    (hbij : Function.Bijective α)
    (hmapsα : ∀ s : NonemptyFinset I, Set.MapsTo α (G s).1 (G s).1) :
    α = id ∧ β = φ :=
  eq_id_of_satisfiesP2_comp_of_injective hP2 hcomp hinf hbij.injective hmapsα

/-- Deduction of `α = id` for bijective interval-max-superset maps on `ℕ` via `P₂`-indivisibility
applied to `Nat.succ ∘ α`. -/
theorem eq_id_of_bijective_of_interval_max_via_irreducibility {α : ℕ → ℕ}
    {G : NonemptyFinset ℕ → NatInterval}
    (h : ∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).nonempty ∈ α '' s.1)
    (hbij : Function.Bijective α) :
    α = id := by
  let u : NonemptyFinset ℕ → ℕ := fun s ↦ ((h s).2.2).choose
  have hu : ∀ s : NonemptyFinset ℕ, u s ∈ s.1 ∧ α (u s) = (G s).1.max' (G s).nonempty :=
    fun s ↦ ((h s).2.2).choose_spec
  let G' : NonemptyFinset ℕ → NonemptyFinset ℕ := fun s ↦ (G s).toNonemptyFinset
  have hP2 : SatisfiesP2 (Nat.succ ∘ α) G' u :=
    satisfiesP2_iff.mpr (forall_interval_P2_succ_comp_of_injective h hbij.injective hu)
  have hinf : ∀ s : NonemptyFinset ℕ, ∃ a ∈ (G' s).1, (forwardOrbit Nat.succ a).Infinite :=
    fun s ↦ let ⟨a, ha⟩ := (G' s).2; ⟨a, ha, forwardOrbit_succ_infinite a⟩
  exact (eq_id_of_satisfiesP2_comp hP2 rfl hinf hbij fun s ↦ (h s).2.1).1

end IrreducibilityPhiGu

end Papers.arxiv_2210_11412
