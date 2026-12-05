module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_32.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Sum

/-!
# High-Girth Non-3-Colorable Graphs (Helper for Theorem 5.2)

Self-contained finite probabilistic-alteration proof of Erdős's theorem (1959) specialized to
3-colorability: for every `m : ℕ`, there exists a finite nonempty graph `H` that is not 3-colorable
yet every subgraph of `H` on at most `m` vertices is acyclic (hence 3-colorable).
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph

/-- Canonical ordered pairs on `Fin n` serving as potential edges. -/
private abbrev PairEdge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Simple graph on `Fin n` determined by a subset `E : Finset (PairEdge n)` of edges. -/
private def simpleGraphOfEdges {n : ℕ} (E : Finset (PairEdge n)) : SimpleGraph (Fin n) where
  Adj u v := (∃ h : u < v, ⟨(u, v), h⟩ ∈ E) ∨ (∃ h : v < u, ⟨(v, u), h⟩ ∈ E)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl u h⟩

private def mkPairEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : PairEdge n :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private lemma simpleGraphOfEdges_adj_iff {n : ℕ} (E : Finset (PairEdge n))
    {u v : Fin n} (hne : u ≠ v) :
    (simpleGraphOfEdges E).Adj u v ↔ mkPairEdge hne ∈ E := by
  unfold simpleGraphOfEdges mkPairEdge
  split_ifs with hlt
  · constructor
    · rintro (⟨_, h⟩ | ⟨hgt, _⟩)
      · exact h
      · exact False.elim (lt_asymm hlt hgt)
    · intro h; exact Or.inl ⟨hlt, h⟩
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    constructor
    · rintro (⟨hlt', _⟩ | ⟨_, h⟩)
      · exact False.elim (hlt hlt')
      · exact h
    · intro h; exact Or.inr ⟨hgt, h⟩

/-- Bernoulli weight `p^|E| (1 - p)^(|U| - |E|)` on `E : Finset α`. -/
private noncomputable def bernWeight {α : Type*} [Fintype α] (p : ℝ) (E : Finset α) : ℝ :=
  p ^ E.card * (1 - p) ^ (Fintype.card α - E.card)

private lemma bernWeight_nonneg {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset α) : 0 ≤ bernWeight p E :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left t (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg fun x _ ↦ hf x) (add_le_add le_rfl ih)

private lemma sum_bernWeight_eq_one {α : Type*} [Fintype α] (p : ℝ) :
    ∑ E : Finset α, bernWeight p E = 1 := by
  classical
  have hpow : ∑ E ∈ (Finset.univ : Finset α).powerset,
      (∏ _a ∈ E, p) * (∏ _a ∈ Finset.univ \ E, (1 - p)) =
      ∏ _a ∈ (Finset.univ : Finset α), (p + (1 - p)) := by
    rw [Finset.prod_add]
  have h1 : ∏ _a ∈ (Finset.univ : Finset α), (p + (1 - p)) = 1 := by simp
  rw [h1] at hpow
  rw [← hpow, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ]
  rfl

private lemma sum_bernWeight_subset {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S : Finset α) :
    ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ S ⊆ E), bernWeight p E = p ^ S.card := by
  let rest : Finset α := Finset.univ \ S
  have hpow : ∑ T ∈ rest.powerset,
      (∏ _a ∈ T, p) * (∏ _a ∈ rest \ T, (1 - p)) = 1 := by
    rw [← Finset.prod_add]; simp
  have hbij : ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ S ⊆ E), bernWeight p E =
      p ^ S.card * ∑ T ∈ rest.powerset, (∏ _a ∈ T, p) * (∏ _a ∈ rest \ T, (1 - p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun E _ ↦ E \ S) ?_ ?_ ?_ ?_
    · intro E _
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.subset_univ E) Finset.Subset.rfl
    · intro E₁ hE₁ E₂ hE₂ h12
      have h1 : S ⊆ E₁ := (Finset.mem_filter.mp hE₁).2
      have h2 : S ⊆ E₂ := (Finset.mem_filter.mp hE₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h12]
    · intro T hT
      have hTsub : T ⊆ rest := Finset.mem_powerset.mp hT
      have hdisj : Disjoint T S :=
        Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hTsub hx)).2
      refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
    · intro E hE
      have hSE : S ⊆ E := (Finset.mem_filter.mp hE).2
      have hcard_sdiff : (E \ S).card = E.card - S.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSE]
      have hcard_S_le : S.card ≤ E.card := Finset.card_le_card hSE
      have hrest_sdiff : rest \ (E \ S) = Finset.univ \ E := by
        ext x; simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hnot⟩ hxE; exact hnot ⟨hxE, hxS⟩
        · intro hxE; exact ⟨fun hxS ↦ hxE (hSE hxS), fun h ↦ hxE h.1⟩
      rw [Finset.prod_const, Finset.prod_const, hrest_sdiff, hcard_sdiff,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, bernWeight,
        ← mul_assoc, ← pow_add, Nat.add_sub_of_le hcard_S_le]
  rw [hbij, hpow, mul_one]

private lemma sum_bernWeight_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S : Finset α) :
    ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ Disjoint E S), bernWeight p E =
      (1 - p) ^ S.card := by
  let rest : Finset α := Finset.univ \ S
  have hpow : ∑ T ∈ rest.powerset,
      (∏ _a ∈ T, p) * (∏ _a ∈ rest \ T, (1 - p)) = 1 := by
    rw [← Finset.prod_add]; simp
  have hbij : ∑ E ∈ Finset.univ.filter (fun E : Finset α ↦ Disjoint E S), bernWeight p E =
      (1 - p) ^ S.card * ∑ T ∈ rest.powerset, (∏ _a ∈ T, p) * (∏ _a ∈ rest \ T, (1 - p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun E _ ↦ E) ?_ ?_ ?_ ?_
    · intro E hE
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        Finset.disjoint_left.mp (Finset.mem_filter.mp hE).2 hx⟩
    · intro _ _ _ _ h; exact h
    · intro T hT
      have hTsub : T ⊆ rest := Finset.mem_powerset.mp hT
      have hdisj : Disjoint T S :=
        Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hTsub hx)).2
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩, rfl⟩
    · intro E hE
      have hdisj : Disjoint E S := (Finset.mem_filter.mp hE).2
      have hEsub : E ⊆ rest := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
      have hcard_rest : rest.card = Fintype.card α - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hcard_rs : (rest \ E).card = Fintype.card α - S.card - E.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEsub, hcard_rest]
      have hsum_le : S.card + E.card ≤ Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hdisj.symm]
        exact Finset.card_le_univ _
      rw [Finset.prod_const, Finset.prod_const, hcard_rs, bernWeight]
      have heq : S.card + (Fintype.card α - S.card - E.card) = Fintype.card α - E.card := by omega
      calc p ^ E.card * (1 - p) ^ (Fintype.card α - E.card)
          = (1 - p) ^ (S.card + (Fintype.card α - S.card - E.card)) * p ^ E.card := by
            rw [heq, mul_comm]
        _ = (1 - p) ^ S.card * (p ^ E.card * (1 - p) ^ (Fintype.card α - S.card - E.card)) := by
            rw [pow_add]; ring
  rw [hbij, hpow, mul_one]

private lemma fin_ne_next_mod {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    i ≠ ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
  intro h
  have hv : i.val = (i.val + 1) % ℓ := congrArg Fin.val h
  have hi := i.isLt
  by_cases h1 : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : i.val + 1 = ℓ := by omega
    rw [h2, Nat.mod_self] at hv; omega

/-- Edge set of a simple `ℓ`-cycle given by an injective tuple `v : Fin ℓ → Fin n` (`3 ≤ ℓ`). -/
private noncomputable def cycleTupleEdges {n ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (v : { f : Fin ℓ → Fin n // Function.Injective f }) : Finset (PairEdge n) := by
  classical
  exact Finset.univ.image fun i : Fin ℓ ↦
    mkPairEdge (v.2.ne (fin_ne_next_mod hℓ i))

private lemma card_cycleTupleEdges {n ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (v : { f : Fin ℓ → Fin n // Function.Injective f }) :
    (cycleTupleEdges hℓ v).card = ℓ := by
  classical
  unfold cycleTupleEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ heq
    have hpair : ∀ (i : Fin ℓ),
        let e := mkPairEdge (v.2.ne (fin_ne_next_mod hℓ i))
        s(e.1.1, e.1.2) = s(v.1 i, v.1 ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      dsimp only [mkPairEdge]
      split_ifs
      · rfl
      · exact Sym2.eq_swap
    have hs : s(v.1 i₁, v.1 ⟨(i₁.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) =
        s(v.1 i₂, v.1 ⟨(i₂.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩) := by
      dsimp only at heq
      rw [← hpair i₁, ← hpair i₂, heq]
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact v.2 h1
    · have hi1 := v.2 h1
      have hi2 := v.2 h2
      have hv1 : i₁.val = (i₂.val + 1) % ℓ := congrArg Fin.val hi1
      have hv2 : (i₁.val + 1) % ℓ = i₂.val := congrArg Fin.val hi2
      have hlt1 := i₁.isLt; have hlt2 := i₂.isLt
      have hmod2 : (i₂.val + 2) % ℓ = i₂.val := by
        calc (i₂.val + 2) % ℓ = ((i₂.val + 1) % ℓ + 1) % ℓ := by
              rw [show i₂.val + 2 = (i₂.val + 1) + 1 by omega]
              simp only [Nat.add_mod, Nat.mod_mod]
          _ = (i₁.val + 1) % ℓ := by rw [← hv1]
          _ = i₂.val := hv2
      by_cases hlt : i₂.val + 2 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
      · have hsub : i₂.val + 2 - ℓ < ℓ := by omega
        have hmod' : (i₂.val + 2) % ℓ = i₂.val + 2 - ℓ := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
        rw [hmod'] at hmod2; omega

private lemma getElem_support_eq_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (k : ℕ) (hk : k < q.support.length) :
    q.support[k] = q.getVert k := by
  induction q generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp at hk
  | cons _ p ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact ih k (by simpa [Walk.support_cons] using hk)

/-- Erdős (1959) high-girth non-3-colorable finite graph via elementary finite Bernoulli sums. -/
theorem exists_highGirth_not_threeColorable (m : ℕ) :
    ∃ H : FinGraph, ¬ threeColorableClass H ∧
      ∀ F : FinGraph, F.n ≤ m → Nonempty (F.graph.Copy H.graph) → threeColorableClass F := by
  classical
  let g : ℕ := max 3 m
  have hg3 : 3 ≤ g := le_max_left 3 m
  let k : ℕ := max 48 (4 * g + 1)
  have hk48 : 48 ≤ k := le_max_left 48 _
  let K : ℕ := 6 * k
  have hKpos : 1 ≤ K := by omega
  let n : ℕ := K ^ (2 * g)
  have hnpos : 1 ≤ n := Nat.one_le_pow _ _ hKpos
  have h6dvd : 6 ∣ n := by
    have h1 : 6 ∣ K := ⟨k, rfl⟩
    have h3 : n = K * K ^ (2 * g - 1) := by
      conv_lhs =>
        rw [show n = K ^ (2 * g) from rfl, show 2 * g = 2 * g - 1 + 1 by omega, pow_succ']
    rw [h3]
    exact dvd_mul_of_dvd_left h1 _
  let a : ℕ := n / 6
  have h6a : 6 * a = n := Nat.mul_div_cancel' h6dvd
  have ha2 : 2 ≤ a := by
    have hK6 : 6 ≤ K := by omega
    have hK2 : 12 ≤ K ^ (2 * g) := by
      calc 12 ≤ 6 ^ 2 := by omega
        _ ≤ K ^ 2 := Nat.pow_le_pow_left hK6 2
        _ ≤ K ^ (2 * g) := Nat.pow_le_pow_right hKpos (by omega)
    omega
  let p : ℝ := 1 / (K ^ (2 * g - 1) : ℝ)
  have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (pow_pos hKposR _)]
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
    exact one_le_pow₀ h1
  have hnp : (n : ℝ) * p = (K : ℝ) := by
    dsimp only [n, p]
    rw [Nat.cast_pow, mul_one_div, div_eq_iff (ne_of_gt (pow_pos hKposR _))]
    rw [← pow_succ', show 2 * g - 1 + 1 = 2 * g by omega]
  -- Count of short cycle tuples (`3 ≤ ℓ ≤ g`) present in `E`.
  let cycCount (E : Finset (PairEdge n)) : ℕ :=
    ∑ ℓ ∈ Finset.Icc 3 g,
      if hℓ : 3 ≤ ℓ then
        (Finset.univ.filter fun v : { f : Fin ℓ → Fin n // Function.Injective f } ↦
          cycleTupleEdges hℓ v ⊆ E).card
      else 0
  -- Upper bound on `∑_E w(E) * cycCount(E)`: strictly less than `n / 4`.
  have hExpCyc :
      ∑ E : Finset (PairEdge n), bernWeight p E * (cycCount E : ℝ) < (n : ℝ) / 4 := by
    have hswap : ∑ E : Finset (PairEdge n), bernWeight p E * (cycCount E : ℝ) =
        ∑ ℓ ∈ Finset.Icc 3 g,
          if hℓ : 3 ≤ ℓ then
            (Fintype.card { f : Fin ℓ → Fin n // Function.Injective f } : ℝ) * p ^ ℓ
          else 0 := by
      simp_rw [cycCount, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ hℓmem ↦ ?_
      have hℓ : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
      simp only [hℓ, ↓reduceDIte]
      have hcard_sum : ∀ E : Finset (PairEdge n),
          ((Finset.univ.filter fun v : { f : Fin ℓ → Fin n // Function.Injective f } ↦
            cycleTupleEdges hℓ v ⊆ E).card : ℝ) =
          ∑ v : { f : Fin ℓ → Fin n // Function.Injective f },
            if cycleTupleEdges hℓ v ⊆ E then (1 : ℝ) else 0 := fun E ↦ by
        simp [Finset.sum_boole]
      simp_rw [hcard_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ v : { f : Fin ℓ → Fin n // Function.Injective f },
          ∑ E : Finset (PairEdge n),
            bernWeight p E * (if cycleTupleEdges hℓ v ⊆ E then 1 else 0) = p ^ ℓ := fun v ↦ by
        have h1 : ∑ E : Finset (PairEdge n),
            bernWeight p E * (if cycleTupleEdges hℓ v ⊆ E then 1 else 0) =
            ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦ cycleTupleEdges hℓ v ⊆ E),
              bernWeight p E := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun E _ ↦ by split_ifs <;> ring
        rw [h1, sum_bernWeight_subset p (cycleTupleEdges hℓ v), card_cycleTupleEdges hℓ v]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hswap]
    have hle_sum : ∑ ℓ ∈ Finset.Icc 3 g,
        (if hℓ : 3 ≤ ℓ then
          (Fintype.card { f : Fin ℓ → Fin n // Function.Injective f } : ℝ) * p ^ ℓ
        else 0) ≤ (g : ℝ) * (K : ℝ) ^ g := by
      calc ∑ ℓ ∈ Finset.Icc 3 g,
            (if hℓ : 3 ≤ ℓ then
              (Fintype.card { f : Fin ℓ → Fin n // Function.Injective f } : ℝ) * p ^ ℓ
            else 0)
          ≤ ∑ _ℓ ∈ Finset.Icc 3 g, (K : ℝ) ^ g := by
            refine Finset.sum_le_sum fun ℓ hℓmem ↦ ?_
            have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
            have hℓg : ℓ ≤ g := (Finset.mem_Icc.mp hℓmem).2
            simp only [hℓ3, ↓reduceDIte]
            have hcard_le :
                Fintype.card { f : Fin ℓ → Fin n // Function.Injective f } ≤ n ^ ℓ := by
              have h1 := Fintype.card_subtype_le (fun f : Fin ℓ → Fin n ↦ Function.Injective f)
              simpa [Fintype.card_fun, Fintype.card_fin] using h1
            have hcardR : (Fintype.card { f : Fin ℓ → Fin n // Function.Injective f } : ℝ) ≤
                (n : ℝ) ^ ℓ := by exact_mod_cast hcard_le
            calc (Fintype.card { f : Fin ℓ → Fin n // Function.Injective f } : ℝ) * p ^ ℓ
                ≤ (n : ℝ) ^ ℓ * p ^ ℓ := mul_le_mul_of_nonneg_right hcardR (pow_nonneg hp0 _)
              _ = ((n : ℝ) * p) ^ ℓ := (mul_pow _ _ _).symm
              _ = (K : ℝ) ^ ℓ := by rw [hnp]
              _ ≤ (K : ℝ) ^ g := pow_le_pow_right₀ (by exact_mod_cast hKpos) hℓg
        _ = ((Finset.Icc 3 g).card : ℝ) * (K : ℝ) ^ g := by simp
        _ ≤ (g : ℝ) * (K : ℝ) ^ g := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hKposR) _)
            have hc : (Finset.Icc 3 g).card ≤ g := by rw [Nat.card_Icc]; omega
            exact_mod_cast hc
    have hlt_n4 : (g : ℝ) * (K : ℝ) ^ g < (n : ℝ) / 4 := by
      have h4g : 4 * g < K ^ g := by
        have h1 : 4 * g < K := by
          have : 4 * g + 1 ≤ k := le_max_right 48 _; omega
        exact lt_of_lt_of_le h1 (Nat.le_self_pow (by omega) K)
      have hmul : 4 * g * K ^ g < K ^ g * K ^ g :=
        Nat.mul_lt_mul_of_pos_right h4g (Nat.pow_pos hKpos)
      have hsq : K ^ g * K ^ g = n := by
        dsimp only [n]; rw [← pow_add, two_mul]
      rw [hsq] at hmul
      have hmulR : (4 : ℝ) * (g : ℝ) * (K : ℝ) ^ g < (n : ℝ) := by exact_mod_cast hmul
      linarith
    exact lt_of_le_of_lt hle_sum hlt_n4
  -- Markov bound: weight of graphs with `n ≤ 2 * cycCount E` is `< 1 / 2`.
  have hBadCyc : ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦ n ≤ 2 * cycCount E),
      bernWeight p E < 1 / 2 := by
    have h1 : ((n : ℝ) / 2) *
        ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦ n ≤ 2 * cycCount E),
          bernWeight p E ≤
        ∑ E : Finset (PairEdge n), bernWeight p E * (cycCount E : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦ n ≤ 2 * cycCount E),
              ((n : ℝ) / 2) * bernWeight p E
          ≤ ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦ n ≤ 2 * cycCount E),
              bernWeight p E * (cycCount E : ℝ) := by
            refine Finset.sum_le_sum fun E hE ↦ ?_
            have hle : (n : ℝ) ≤ 2 * (cycCount E : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hE).2
            nlinarith [bernWeight_nonneg hp0 hp1 E]
        _ ≤ ∑ E : Finset (PairEdge n), bernWeight p E * (cycCount E : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun E ↦
              mul_nonneg (bernWeight_nonneg hp0 hp1 E) (Nat.cast_nonneg _)
    have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    nlinarith
  -- Union bound for existence of an independent set of size `a`: weight `< 1 / 2`.
  let pairsIn (A : Finset (Fin n)) : Finset (PairEdge n) :=
    Finset.univ.filter fun e : PairEdge n ↦ e.1.1 ∈ A ∧ e.1.2 ∈ A
  have hcard_pairsIn : ∀ A : Finset (Fin n), (pairsIn A).card = A.card.choose 2 := fun A ↦ by
    rw [← Finset.card_powersetCard 2 A]
    refine Finset.card_bij (fun (e : PairEdge n) _ ↦ ({e.1.1, e.1.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro e he
      have hmem := (Finset.mem_filter.mp he).2
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, Finset.card_pair (ne_of_lt e.2)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem.1
      · exact hmem.2
    · intro e₁ _ e₂ _ heq
      have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
      have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Subtype.ext
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact False.elim (ne_of_lt e₁.2 (h1.trans h2.symm))
      · exact Prod.ext h1 h2
      · exact False.elim (lt_asymm e₁.2 (h1 ▸ h2 ▸ e₂.2))
      · exact False.elim (ne_of_lt e₁.2 (h1.trans h2.symm))
    · intro s hs
      have hsub := (Finset.mem_powersetCard.mp hs).1
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨⟨(x, y), hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (by simp), hsub (by simp)⟩, rfl⟩
      · exact ⟨⟨(y, x), hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (by simp), hsub (by simp)⟩,
          Finset.pair_comm y x⟩
  have hBadIndep :
      ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦
        ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, Disjoint E (pairsIn A)),
        bernWeight p E < 1 / 2 := by
    calc ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦
            ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, Disjoint E (pairsIn A)),
            bernWeight p E
        ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            ∑ E ∈ Finset.univ.filter (fun E : Finset (PairEdge n) ↦ Disjoint E (pairsIn A)),
              bernWeight p E := by
          have hsub : Finset.univ.filter (fun E : Finset (PairEdge n) ↦
              ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, Disjoint E (pairsIn A)) ⊆
              ((Finset.univ : Finset (Fin n)).powersetCard a).biUnion fun A ↦
                Finset.univ.filter (fun E : Finset (PairEdge n) ↦ Disjoint E (pairsIn A)) := by
            intro E hE
            obtain ⟨A, hA, hdisj⟩ := (Finset.mem_filter.mp hE).2
            exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ E, hdisj⟩⟩
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun E _ _ ↦ bernWeight_nonneg hp0 hp1 E))
            (sum_biUnion_le_of_nonneg fun E ↦ bernWeight_nonneg hp0 hp1 E)
      _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (1 - p) ^ a.choose 2 := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          rw [sum_bernWeight_disjoint p (pairsIn A), hcard_pairsIn A,
            (Finset.mem_powersetCard.mp hA).2]
      _ = (n.choose a : ℝ) * (1 - p) ^ a.choose 2 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * Real.exp (-p * (a.choose 2 : ℝ)) := by
          have hch : (n.choose a : ℝ) ≤ (2 : ℝ) ^ n := by
            have h1 : n.choose a ≤ 2 ^ n := by
              rw [← Nat.sum_range_choose n]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_range.mpr (by omega))
            exact_mod_cast h1
          have hexp : (1 - p) ^ a.choose 2 ≤ Real.exp (-p * (a.choose 2 : ℝ)) := by
            have h1 : 1 - p ≤ Real.exp (-p) := by
              have := Real.add_one_le_exp (-p); linarith
            calc (1 - p) ^ a.choose 2
                ≤ (Real.exp (-p)) ^ a.choose 2 := pow_le_pow_left₀ (by linarith) h1 _
              _ = Real.exp ((a.choose 2 : ℕ) * (-p)) := (Real.exp_nat_mul (-p) _).symm
              _ = Real.exp (-p * (a.choose 2 : ℝ)) := by ring_nf
          exact mul_le_mul hch hexp (pow_nonneg (by linarith) _) (by positivity)
      _ < 1 / 2 := by
          have h2le : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          have h2pow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
            calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2le n
              _ = Real.exp ((n : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 n).symm
              _ = Real.exp (n : ℝ) := by simp
          have hchoose_lb : (a : ℝ) * (a : ℝ) / 4 ≤ (a.choose 2 : ℝ) := by
            have h1 : 2 * a.choose 2 = a * (a - 1) := by
              rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
            have h2 : a * a ≤ 2 * (a * (a - 1)) := by
              have : a ≤ 2 * (a - 1) := by omega
              nlinarith
            have h3 : a * a ≤ 4 * a.choose 2 := by omega
            have h3R : (a : ℝ) * (a : ℝ) ≤ 4 * (a.choose 2 : ℝ) := by exact_mod_cast h3
            linarith
          have hpa : (2 : ℝ) * (n : ℝ) ≤ p * (a.choose 2 : ℝ) := by
            have haR : (6 : ℝ) * (a : ℝ) = (n : ℝ) := by exact_mod_cast h6a
            have hkR : (48 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk48
            have hKR : (K : ℝ) = 6 * (k : ℝ) := by exact_mod_cast rfl
            have h1 : p * ((a : ℝ) * (a : ℝ) / 4) ≤ p * (a.choose 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hchoose_lb hp0
            have h2 : p * ((a : ℝ) * (a : ℝ) / 4) = ((k : ℝ) / 24) * (n : ℝ) := by
              have ha_eq : (a : ℝ) = (n : ℝ) / 6 := by linarith
              rw [ha_eq]
              calc p * ((n : ℝ) / 6 * ((n : ℝ) / 6) / 4)
                  = ((n : ℝ) * p) * (n : ℝ) / 144 := by ring
                _ = (K : ℝ) * (n : ℝ) / 144 := by rw [hnp]
                _ = (6 * (k : ℝ)) * (n : ℝ) / 144 := by rw [hKR]
                _ = ((k : ℝ) / 24) * (n : ℝ) := by ring
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
          have hprod_le : (2 : ℝ) ^ n * Real.exp (-p * (a.choose 2 : ℝ)) ≤ Real.exp (-1) := by
            calc (2 : ℝ) ^ n * Real.exp (-p * (a.choose 2 : ℝ))
                ≤ Real.exp (n : ℝ) * Real.exp (-p * (a.choose 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2pow (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((n : ℝ) + -p * (a.choose 2 : ℝ)) := (Real.exp_add _ _).symm
              _ ≤ Real.exp (-1) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
                  linarith
          have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
            have h2 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
            rw [h2]
            have h := Real.exp_one_gt_d9
            linarith
          exact lt_of_le_of_lt hprod_le hexp_neg1
  -- Existence of a good edge set `E₀` avoiding both bad events.
  have hexGood : ∃ E₀ : Finset (PairEdge n),
      2 * cycCount E₀ < n ∧
      ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, ¬ Disjoint E₀ (pairsIn A) := by
    by_contra hall
    push Not at hall
    let B1 := Finset.univ.filter (fun E : Finset (PairEdge n) ↦ n ≤ 2 * cycCount E)
    let B2 := Finset.univ.filter (fun E : Finset (PairEdge n) ↦
      ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, Disjoint E (pairsIn A))
    have hcov : (Finset.univ : Finset (Finset (PairEdge n))) ⊆ B1 ∪ B2 := by
      intro E _
      rw [Finset.mem_union]
      by_cases h1 : n ≤ 2 * cycCount E
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ E, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ E, hall E (by omega)⟩)
    have hsum1 := sum_bernWeight_eq_one (α := PairEdge n) p
    have hle : (1 : ℝ) ≤ (∑ E ∈ B1, bernWeight p E) + ∑ E ∈ B2, bernWeight p E := by
      rw [← hsum1]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov
        (fun E _ _ ↦ bernWeight_nonneg hp0 hp1 E))
        (sum_union_le_of_nonneg fun E _ ↦ bernWeight_nonneg hp0 hp1 E)
    linarith
  obtain ⟨E₀, hE₀cyc, hE₀indep⟩ := hexGood
  -- Alteration: delete one vertex `v.1 ⟨0, _⟩` from every short cycle tuple in `E₀`.
  let delSet : Finset (Fin n) :=
    (Finset.Icc 3 g).biUnion fun ℓ ↦
      if hℓ : 3 ≤ ℓ then
        (Finset.univ.filter fun v : { f : Fin ℓ → Fin n // Function.Injective f } ↦
          cycleTupleEdges hℓ v ⊆ E₀).image fun v ↦ v.1 ⟨0, by omega⟩
      else ∅
  have hdel_le : delSet.card ≤ cycCount E₀ := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    split_ifs with hℓ
    · exact Finset.card_image_le
    · simp
  let S : Finset (Fin n) := Finset.univ \ delSet
  have hScard : 3 * a < S.card := by
    have h1 : S.card = n - delSet.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hSne : Nonempty (S : Set (Fin n)) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨x, Finset.mem_coe.mpr hx⟩⟩
  let H := FinGraph.ofSimpleGraph ((simpleGraphOfEdges E₀).induce (S : Set (Fin n)))
  have hHiso := FinGraph.isoOfSimpleGraph ((simpleGraphOfEdges E₀).induce (S : Set (Fin n)))
  refine ⟨H, ?_, ?_⟩
  · -- `H` is not 3-colorable because `|S| > 3a` forces a monochromatic subset of size `a`.
    rw [threeColorableClass_iff]
    rintro ⟨col⟩
    let colS : ((simpleGraphOfEdges E₀).induce (S : Set (Fin n))).Coloring (Fin 3) :=
      col.comp hHiso.symm.toHom
    have hsum : ∑ c : Fin 3, (Finset.univ.filter fun x : (S : Set (Fin n)) ↦ colS x = c).card =
        S.card := by
      have h1 := (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (S : Set (Fin n)))) (f := colS)
        (fun _ _ ↦ Finset.mem_univ _)).symm
      simpa using h1
    have hexC : ∃ c : Fin 3,
        a ≤ (Finset.univ.filter fun x : (S : Set (Fin n)) ↦ colS x = c).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ c : Fin 3, (Finset.univ.filter fun x : (S : Set (Fin n)) ↦ colS x = c).card <
          ∑ _c : Fin 3, a :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun c _ ↦ hall c)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      omega
    obtain ⟨c₀, hc₀⟩ := hexC
    let cls := (Finset.univ.filter fun x : (S : Set (Fin n)) ↦ colS x = c₀).image Subtype.val
    have hclscard : a ≤ cls.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hc₀
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hclscard
    have hnotDisj := hE₀indep A (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩)
    rw [Finset.not_disjoint_iff] at hnotDisj
    obtain ⟨e, heE₀, heA⟩ := hnotDisj
    have huA : e.1.1 ∈ A := (Finset.mem_filter.mp heA).2.1
    have hvA : e.1.2 ∈ A := (Finset.mem_filter.mp heA).2.2
    obtain ⟨uS, huS, huEq⟩ := Finset.mem_image.mp (hAsub huA)
    obtain ⟨vS, hvS, hvEq⟩ := Finset.mem_image.mp (hAsub hvA)
    have hcu : colS uS = c₀ := (Finset.mem_filter.mp huS).2
    have hcv : colS vS = c₀ := (Finset.mem_filter.mp hvS).2
    have hadj : ((simpleGraphOfEdges E₀).induce (S : Set (Fin n))).Adj uS vS := by
      change (simpleGraphOfEdges E₀).Adj uS.1 vS.1
      rw [huEq, hvEq]
      exact Or.inl ⟨e.2, heE₀⟩
    exact colS.valid hadj (hcu.trans hcv.symm)
  · -- Every subgraph `F` of order `≤ m` embedded in `H` is acyclic, hence 3-colorable.
    intro F hFm ⟨c⟩
    rw [threeColorableClass_iff]
    have hAcyc : F.graph.IsAcyclic := by
      intro u₀ p hp
      let q := p.map (hHiso.toCopy.comp c).toHom
      have hq : q.IsCycle := hp.map (hHiso.toCopy.comp c).injective
      set ℓ := q.length
      have hℓ3 : 3 ≤ ℓ := hq.three_le_length
      have hℓg : ℓ ≤ g := by
        have hle : p.length ≤ F.n := by
          have := List.Nodup.length_le_card hp.support_nodup
          rw [List.length_tail, Walk.length_support, Fintype.card_fin] at this
          simpa using this
        have hql : q.length = p.length := Walk.length_map _ p
        omega
      let f : Fin ℓ → Fin n := fun i ↦ (q.getVert i.val).1
      have hfinj : Function.Injective f := by
        intro i j hij
        have hsub : q.getVert i.val = q.getVert j.val := Subtype.ext hij
        have hnodup : q.support.tail.Nodup := hq.support_nodup
        have hlen_sup : q.support.length = ℓ + 1 := Walk.length_support q
        have htail_len : q.support.tail.length = ℓ := by rw [List.length_tail, hlen_sup]; omega
        have htail_get : ∀ k : ℕ, (hk : k < ℓ) →
            q.support.tail[k]'(by omega) = q.getVert (k + 1) := by
          intro k hk
          rw [List.getElem_tail]
          exact getElem_support_eq_getVert q (k + 1) (by omega)
        by_cases hi0 : i.val = 0
        · by_cases hj0 : j.val = 0
          · exact Fin.ext (hi0.trans hj0.symm)
          · exfalso
            have hj1 : j.val - 1 < ℓ := by have := j.isLt; omega
            have hlast : ℓ - 1 < ℓ := by omega
            have h1 := htail_get (j.val - 1) hj1
            have h2 := htail_get (ℓ - 1) hlast
            have h1' : j.val - 1 + 1 = j.val := by omega
            have h2' : ℓ - 1 + 1 = ℓ := by omega
            rw [h1'] at h1
            rw [h2', Walk.getVert_length] at h2
            have hi_eq : q.getVert i.val = q.getVert 0 := by rw [hi0]
            rw [hi_eq, Walk.getVert_zero] at hsub
            have hteq : q.support.tail[j.val - 1]'(by omega) =
                q.support.tail[ℓ - 1]'(by omega) :=
              h1.trans (hsub.symm.trans h2.symm)
            have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨j.val - 1, by omega⟩) (a₂ := ⟨ℓ - 1, by omega⟩) hteq
            have : j.val - 1 = ℓ - 1 := congrArg Fin.val hidx
            have := j.isLt
            omega
        · by_cases hj0 : j.val = 0
          · exfalso
            have hi1 : i.val - 1 < ℓ := by have := i.isLt; omega
            have hlast : ℓ - 1 < ℓ := by omega
            have h1 := htail_get (i.val - 1) hi1
            have h2 := htail_get (ℓ - 1) hlast
            have h1' : i.val - 1 + 1 = i.val := by omega
            have h2' : ℓ - 1 + 1 = ℓ := by omega
            rw [h1'] at h1
            rw [h2', Walk.getVert_length] at h2
            have hj_eq : q.getVert j.val = q.getVert 0 := by rw [hj0]
            rw [hj_eq, Walk.getVert_zero] at hsub
            have hteq : q.support.tail[i.val - 1]'(by omega) =
                q.support.tail[ℓ - 1]'(by omega) :=
              h1.trans (hsub.trans h2.symm)
            have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨ℓ - 1, by omega⟩) hteq
            have : i.val - 1 = ℓ - 1 := congrArg Fin.val hidx
            have := i.isLt
            omega
          · have hi1 : i.val - 1 < ℓ := by have := i.isLt; omega
            have hj1 : j.val - 1 < ℓ := by have := j.isLt; omega
            have h1 := htail_get (i.val - 1) hi1
            have h2 := htail_get (j.val - 1) hj1
            have hi' : i.val - 1 + 1 = i.val := by omega
            have hj' : j.val - 1 + 1 = j.val := by omega
            rw [hi'] at h1; rw [hj'] at h2
            have hteq : q.support.tail[i.val - 1]'(by omega) =
                q.support.tail[j.val - 1]'(by omega) :=
              h1.trans (hsub.trans h2.symm)
            have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
              (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨j.val - 1, by omega⟩) hteq
            have : i.val - 1 = j.val - 1 := congrArg Fin.val hidx
            exact Fin.ext (by omega)
      have hsubE₀ : cycleTupleEdges hℓ3 ⟨f, hfinj⟩ ⊆ E₀ := by
        intro e he
        unfold cycleTupleEdges at he
        rw [Finset.mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        rw [← simpleGraphOfEdges_adj_iff E₀]
        dsimp only
        have hstep := q.adj_getVert_succ (i := i.val) i.isLt
        by_cases hlast : i.val + 1 = ℓ
        · have hmod : (i.val + 1) % ℓ = 0 := by rw [hlast, Nat.mod_self]
          have h1 : f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = (q.getVert 0).1 := by
            simp [f, hmod]
          rw [h1, Walk.getVert_zero]
          have h2 : q.getVert (i.val + 1) = q.getVert ℓ := by rw [hlast]
          rw [h2, Walk.getVert_length] at hstep
          exact hstep
        · have hlt : i.val + 1 < ℓ := by have := i.isLt; omega
          have hmod : (i.val + 1) % ℓ = i.val + 1 := Nat.mod_eq_of_lt hlt
          have h1 : f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ = (q.getVert (i.val + 1)).1 := by
            simp [f, hmod]
          rw [h1]
          exact hstep
      have hv0_del : f ⟨0, by omega⟩ ∈ delSet := by
        refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ3, hℓg⟩, ?_⟩
        simp only [hℓ3, ↓reduceDIte]
        exact Finset.mem_image.mpr
          ⟨⟨f, hfinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubE₀⟩, rfl⟩
      have hv0_S : f ⟨0, by omega⟩ ∈ S := Finset.mem_coe.mp (q.getVert 0).2
      exact (Finset.mem_sdiff.mp hv0_S).2 hv0_del
    exact hAcyc.colorable_two.mono (by omega : 2 ≤ 3)

end Papers.lipics_mfcs_2022_32
