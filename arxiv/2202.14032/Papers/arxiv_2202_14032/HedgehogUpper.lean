module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14032.Defs

/-!
# Generalized Hedgehogs, Sunflower Piercing, and Upper Bound (`arXiv:2202.14032v2`)

Formalizes the Section 4 upper-bound and reduction results of Dubroff–Girão–Hurley–Yap
(`arXiv:2202.14032v2`), all under standard Lean axioms:

* `gen_hedgehogs_ramsey_le` and `gen_hedgehogs_ramsey_gt` — Lemma `lem:gen_hedgehogs`:
  generalized hedgehog Ramsey reduction relating clique rainbow Ramsey numbers to generalized
  hedgehog Ramsey numbers.
* `balancedHedgehog_ramsey_le` and `balancedHedgehog_ramsey_gt` — Lemma
  `lem:hedgehogs_construction`: specialization to `(2 * k + 1)`-uniform balanced hedgehogs.
* `exists_sunflower_of_piercingNumber` — Proposition `fact:deg_gives_matching`: high vertex
  piercing number yields a sunflower of edges pairwise intersecting in that vertex.
* `balancedHedgehog_ramsey_upper` — Theorem `thm:hedgehogs_upper` (a): for every `k`, for all
  sufficiently large `t`, `rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) 2 2 ≤
  t ^ (k + 3)`.
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### Private Combinatorial Helpers -/

private lemma card_subtype_card_eq (n p : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = p} = n.choose p := by
  let e : {S : Finset (Fin n) // S.card = p} ≃
      {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard p} :=
    Equiv.subtypeEquivRight (fun S => by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private lemma exists_superset_card_eq {q p : ℕ} (hpq : p ≤ q)
    (C : Finset (Fin q)) (hC : C.card ≤ p) :
    ∃ S : Finset (Fin q), C ⊆ S ∧ S.card = p := by
  have hcomp : p - C.card ≤ (Finset.univ \ C).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C), Finset.card_fin]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp
  have hdisj : Disjoint C T :=
    Disjoint.mono_right hTsub Finset.disjoint_sdiff
  refine ⟨C ∪ T, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

private lemma card_cliqueColorSet_le {s q n : ℕ}
    (χ : {e : Finset (Fin n) // e.card = s} → Fin q) (S : Finset (Fin n)) :
    (cliqueColorSet χ S).card ≤ S.card.choose s := by
  have hsub : cliqueColorSet χ S ⊆
      (S.powersetCard s).attach.image
        (fun ⟨e, he⟩ => χ ⟨e, (Finset.mem_powersetCard.mp he).2⟩) := by
    intro col hcol
    rw [mem_cliqueColorSet_iff] at hcol
    obtain ⟨e, he, hes, rfl⟩ := hcol
    have hmem : e ∈ S.powersetCard s := Finset.mem_powersetCard.mpr ⟨hes, he⟩
    exact Finset.mem_image.mpr ⟨⟨e, hmem⟩, Finset.mem_attach _ _, rfl⟩
  calc (cliqueColorSet χ S).card
      ≤ ((S.powersetCard s).attach.image
          (fun ⟨e, he⟩ => χ ⟨e, (Finset.mem_powersetCard.mp he).2⟩)).card :=
        Finset.card_le_card hsub
    _ ≤ (S.powersetCard s).attach.card := Finset.card_image_le
    _ = (S.powersetCard s).card := Finset.card_attach
    _ = S.card.choose s := Finset.card_powersetCard s S

private lemma rainbowRamsey_generalizedHedgehog_congr {t k s₁ s₂ q p : ℕ}
    (hs : s₁ = s₂) (h1 : s₁ ≤ k) (h2 : s₂ ≤ k) :
    rainbowRamsey k (generalizedHedgehog t k s₁ h1) q p =
      rainbowRamsey k (generalizedHedgehog t k s₂ h2) q p := by
  subst hs
  rfl

private lemma fin2_eq_zero_or_one (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private lemma exists_disjoint_family {α : Type*}
    (W : Finset α) (s d : ℕ) (hW : s * d ≤ W.card) :
    ∃ A : Fin s → Finset α,
      (∀ i, A i ⊆ W) ∧ (∀ i, (A i).card = d) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) := by
  classical
  obtain ⟨W₀, hW₀sub, hW₀card⟩ := Finset.exists_subset_card_eq hW
  have hcard : Fintype.card (Fin s × Fin d) = Fintype.card W₀ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hW₀card]
  let eqv : Fin s × Fin d ≃ W₀ := Fintype.equivOfCardEq hcard
  let A : Fin s → Finset α := fun i => Finset.univ.image (fun j : Fin d => (eqv (i, j)).1)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact hW₀sub (eqv (i, j)).2
  · intro i
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin d
    · intro j₁ j₂ hj
      have hpair := eqv.injective (Subtype.ext hj)
      exact (Prod.mk.inj hpair).2
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨j₁, -, rfl⟩ := hx₁
    obtain ⟨j₂, -, hEq⟩ := hx₂
    have hpair := eqv.injective (Subtype.ext hEq)
    exact hne (Prod.mk.inj hpair).1.symm

private lemma add_mod_inj_right {s : ℕ} {i j₁ j₂ : Fin s}
    (h : (i.val + j₁.val) % s = (i.val + j₂.val) % s) : j₁ = j₂ := by
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi := i.isLt
  have h1 : (i.val + j₁.val) % s =
      if i.val + j₁.val < s then i.val + j₁.val else i.val + j₁.val - s := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have h2 : (i.val + j₂.val) % s =
      if i.val + j₂.val < s then i.val + j₂.val else i.val + j₂.val - s := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at h
  apply Fin.ext
  split_ifs at h <;> omega

private lemma two_mul_le_succ_factorial {k : ℕ} (hk : 1 ≤ k) :
    2 * k ≤ (k + 1).factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have ih' := ih (by omega)
      rw [Nat.factorial_succ]
      nlinarith

private lemma hedgehog_vert_bound {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) :
    t + k * t.choose (k + 1) ≤ t ^ (k + 1) := by
  have hfac : 2 * k ≤ (k + 1).factorial := two_mul_le_succ_factorial hk
  have hdesc : (k + 1).factorial * t.choose (k + 1) ≤ t ^ (k + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow t (k + 1)
  have h1 : 2 * (k * t.choose (k + 1)) ≤ t ^ (k + 1) := by
    calc 2 * (k * t.choose (k + 1))
        = (2 * k) * t.choose (k + 1) := by ring
      _ ≤ (k + 1).factorial * t.choose (k + 1) := Nat.mul_le_mul_right _ hfac
      _ ≤ t ^ (k + 1) := hdesc
  have h2 : 2 * t ≤ t ^ (k + 1) := by
    calc 2 * t ≤ t * t := Nat.mul_le_mul_right t ht
      _ = t ^ 2 := by ring
      _ ≤ t ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ### Generalized and Balanced Hedgehog Reductions -/

/-- Generalized hedgehog Ramsey reduction: for `s ≤ k`, `1 ≤ p'`, and `k.choose s ≤ q`,
the clique rainbow Ramsey number $r_s(t; q, p'\binom{k}{s} + 1)$ is at most
$r_k(H_t^{(k)}(s); \binom{q}{\binom{k}{s}}, p' + 1)$. -/
theorem gen_hedgehogs_ramsey_le {k s q p' t : ℕ} (hsk : s ≤ k) (hp' : 1 ≤ p')
    (hq : k.choose s ≤ q) :
    cliqueRainbowRamsey s t q (p' * k.choose s + 1) ≤
      rainbowRamsey k (generalizedHedgehog t k s hsk) (q.choose (k.choose s)) (p' + 1) := by
  classical
  set p := k.choose s
  set q' := q.choose p
  have hp_pos : 1 ≤ p := Nat.choose_pos hsk
  have hp_big : 2 ≤ p' * p + 1 := by
    have : 1 ≤ p' * p := Nat.mul_pos hp' hp_pos
    omega
  have hp'_2 : 2 ≤ p' + 1 := by omega
  by_contra hlt
  push Not at hlt
  set n := rainbowRamsey k (generalizedHedgehog t k s hsk) q' (p' + 1)
  obtain ⟨χ, hχ⟩ := (lt_cliqueRainbowRamsey_iff_exists_isRainbow hp_big).mp hlt
  let ePow : {S : Finset (Fin q) // S.card = p} ≃ Fin q' :=
    Fintype.equivOfCardEq (by rw [card_subtype_card_eq, Fintype.card_fin])
  have hpad : ∀ e' : {e : Finset (Fin n) // e.card = k},
      ∃ S : Finset (Fin q), cliqueColorSet χ e'.1 ⊆ S ∧ S.card = p := by
    intro e'
    have hle : (cliqueColorSet χ e'.1).card ≤ p := by
      simpa [e'.2, p] using card_cliqueColorSet_le χ e'.1
    exact exists_superset_card_eq hq (cliqueColorSet χ e'.1) hle
  let padSet : {e : Finset (Fin n) // e.card = k} → Finset (Fin q) :=
    fun e' => (hpad e').choose
  have hpad_sub : ∀ e', cliqueColorSet χ e'.1 ⊆ padSet e' :=
    fun e' => (hpad e').choose_spec.1
  have hpad_card : ∀ e', (padSet e').card = p :=
    fun e' => (hpad e').choose_spec.2
  let χ' : {e : Finset (Fin n) // e.card = k} → Fin q' :=
    fun e' => ePow ⟨padSet e', hpad_card e'⟩
  have hR : IsRainbowRamsey k (generalizedHedgehog t k s hsk) q' (p' + 1) n :=
    (rainbowRamsey_le_iff hp'_2).mp le_rfl
  obtain ⟨f, hf⟩ := isRainbowRamsey_iff.mp hR χ'
  rw [spansFewColors_iff] at hf
  let bodyEmb : Fin t ↪ Fin n :=
    ⟨fun i => f (Sum.inl i), fun _ _ h => Sum.inl.inj (f.injective h)⟩
  let body : Finset (Fin n) := Finset.univ.map bodyEmb
  have hbody_card : body.card = t := by
    rw [Finset.card_map, Finset.card_fin]
  have hbody_cols : p' * p + 1 ≤ (cliqueColorSet χ body).card :=
    isRainbow_iff.mp hχ body hbody_card
  have hcover : cliqueColorSet χ body ⊆
      (colorSet (generalizedHedgehog t k s hsk) χ' f).biUnion
        (fun col => (ePow.symm col).1) := by
    intro col hcol
    rw [mem_cliqueColorSet_iff] at hcol
    obtain ⟨e, he, hesub, rfl⟩ := hcol
    let Xset : Finset (Fin t) := Finset.univ.filter (fun i => bodyEmb i ∈ e)
    have hXmap : Xset.map bodyEmb = e := by
      ext y
      simp only [Finset.mem_map, Xset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hy
        have hyb := hesub hy
        rw [Finset.mem_map] at hyb
        obtain ⟨i, -, rfl⟩ := hyb
        exact ⟨i, hy, rfl⟩
    have hXcard : Xset.card = s := by
      rw [← Finset.card_map bodyEmb, hXmap, he]
    let X : {X : Finset (Fin t) // X.card = s} := ⟨Xset, hXcard⟩
    let edgeH := hedgehogEdge t k s X
    have hedge_mem : edgeH ∈ (generalizedHedgehog t k s hsk).edges :=
      mem_edges_generalizedHedgehog.mpr ⟨X, rfl⟩
    have he'_card : (edgeH.map f).card = k := by
      rw [Finset.card_map]
      exact card_hedgehogEdge hsk X
    let e' : {e : Finset (Fin n) // e.card = k} := ⟨edgeH.map f, he'_card⟩
    have hee' : e ⊆ e'.1 := by
      intro y hy
      rw [← hXmap, Finset.mem_map] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      refine Finset.mem_map.mpr ⟨Sum.inl i, ?_, rfl⟩
      exact mem_hedgehogEdge_iff.mpr (Or.inl ⟨i, hi, rfl⟩)
    have hcol_in : χ ⟨e, he⟩ ∈ cliqueColorSet χ e'.1 :=
      mem_cliqueColorSet_iff.mpr ⟨e, he, hee', rfl⟩
    have hχ'_mem : χ' e' ∈ colorSet (generalizedHedgehog t k s hsk) χ' f :=
      mem_colorSet_iff.mpr ⟨edgeH, hedge_mem, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨χ' e', hχ'_mem, ?_⟩
    have hsymm : (ePow.symm (χ' e')).1 = padSet e' := by
      change (ePow.symm (ePow ⟨padSet e', hpad_card e'⟩)).1 = padSet e'
      rw [Equiv.symm_apply_apply]
    rw [hsymm]
    exact hpad_sub e' hcol_in
  have hbound : (cliqueColorSet χ body).card ≤
      (colorSet (generalizedHedgehog t k s hsk) χ' f).card * p := by
    calc (cliqueColorSet χ body).card
        ≤ ((colorSet (generalizedHedgehog t k s hsk) χ' f).biUnion
            (fun col => (ePow.symm col).1)).card := Finset.card_le_card hcover
      _ ≤ ∑ col ∈ colorSet (generalizedHedgehog t k s hsk) χ' f,
            ((ePow.symm col).1).card := Finset.card_biUnion_le
      _ = ∑ _col ∈ colorSet (generalizedHedgehog t k s hsk) χ' f, p :=
            Finset.sum_congr rfl (fun col _ => (ePow.symm col).2)
      _ = (colorSet (generalizedHedgehog t k s hsk) χ' f).card * p := by
            rw [Finset.sum_const, smul_eq_mul]
  have hf_le : (colorSet (generalizedHedgehog t k s hsk) χ' f).card ≤ p' :=
    Nat.lt_succ_iff.mp hf
  have hmul : (colorSet (generalizedHedgehog t k s hsk) χ' f).card * p ≤ p' * p :=
    Nat.mul_le_mul_right p hf_le
  omega

/-- Strict lower-bound form of the generalized hedgehog Ramsey reduction when `1 ≤ t`. -/
theorem gen_hedgehogs_ramsey_gt {k s q p' t : ℕ} (hsk : s ≤ k) (hp' : 1 ≤ p')
    (hq : k.choose s ≤ q) (ht : 1 ≤ t) :
    cliqueRainbowRamsey s t q (p' * k.choose s + 1) - 1 <
      rainbowRamsey k (generalizedHedgehog t k s hsk) (q.choose (k.choose s)) (p' + 1) := by
  have hle := gen_hedgehogs_ramsey_le (t := t) hsk hp' hq
  have hq'_pos : 1 ≤ q.choose (k.choose s) := Nat.choose_pos hq
  have hcard := card_le_rainbowRamsey (generalizedHedgehog t k s hsk) hq'_pos
    (by omega : 2 ≤ p' + 1)
  have ht_le : t ≤ Fintype.card (GeneralizedHedgehogVert t k s) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.le_add_right _ _
  omega

/-- Balanced hedgehog specialization of the generalized hedgehog Ramsey reduction. -/
theorem balancedHedgehog_ramsey_le {k q t : ℕ} (hq : (2 * k + 1).choose (k + 1) ≤ q) :
    cliqueRainbowRamsey (k + 1) t q ((2 * k + 1).choose (k + 1) + 1) ≤
      rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1))
        (q.choose ((2 * k + 1).choose (k + 1))) 2 := by
  rw [balancedHedgehog_def]
  rw [rainbowRamsey_generalizedHedgehog_congr
    (by omega : ((2 * k + 1) + 1) / 2 = k + 1) (by omega) (by omega)]
  simpa [one_mul] using
    gen_hedgehogs_ramsey_le (k := 2 * k + 1) (s := k + 1) (p' := 1) (t := t)
      (by omega) le_rfl hq

/-- Strict lower-bound form of the balanced hedgehog Ramsey reduction when `1 ≤ t`. -/
theorem balancedHedgehog_ramsey_gt {k q t : ℕ} (hq : (2 * k + 1).choose (k + 1) ≤ q)
    (ht : 1 ≤ t) :
    cliqueRainbowRamsey (k + 1) t q ((2 * k + 1).choose (k + 1) + 1) - 1 <
      rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1))
        (q.choose ((2 * k + 1).choose (k + 1))) 2 := by
  rw [balancedHedgehog_def]
  rw [rainbowRamsey_generalizedHedgehog_congr
    (by omega : ((2 * k + 1) + 1) / 2 = k + 1) (by omega) (by omega)]
  simpa [one_mul] using
    gen_hedgehogs_ramsey_gt (k := 2 * k + 1) (s := k + 1) (p' := 1) (t := t)
      (by omega) le_rfl hq ht

/-! ### Piercing Number and Sunflowers -/

/-- If a vertex `v` in an `r`-uniform hypergraph (`r ≥ 2`) has piercing number at least
`(r - 1) * m`, then there exist `m` edges of `H` containing `v` whose pairwise intersections
are all `{v}`. -/
theorem exists_sunflower_of_piercingNumber {r m : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (v : V) (hr : 2 ≤ r)
    (hτ : (r - 1) * m ≤ piercingNumber H {v}) :
    ∃ E : Finset (Finset V), E.card = m ∧ E ⊆ H.edges ∧
      (∀ e ∈ E, v ∈ e) ∧ (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁ ∩ e₂ = {v}) := by
  induction m with
  | zero =>
    exact ⟨∅, rfl, Finset.empty_subset _, by simp, by simp⟩
  | succ m ih =>
    have hτm : (r - 1) * m ≤ piercingNumber H {v} :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_succ m)) hτ
    obtain ⟨E, hEcard, hEsub, hEv, hEinter⟩ := ih hτm
    let X : Finset V := E.biUnion (fun e => e.erase v)
    have hXcard : X.card ≤ (r - 1) * m := by
      calc X.card
          ≤ ∑ e ∈ E, (e.erase v).card := Finset.card_biUnion_le
        _ = ∑ _e ∈ E, (r - 1) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [Finset.card_erase_of_mem (hEv e he), H.edge_card e (hEsub he)]
        _ = E.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (r - 1) * m := by rw [hEcard, Nat.mul_comm]
    have hXlt : X.card < piercingNumber H {v} := by
      have hstep : (r - 1) * m < (r - 1) * (m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega
    have hXdisj : Disjoint X {v} := by
      rw [Finset.disjoint_singleton_right]
      simp [X]
    have hnotP : ¬ IsPiercingSet H {v} X := fun hP => by
      have := piercingNumber_le_card hP
      omega
    rw [isPiercingSet_iff] at hnotP
    push Not at hnotP
    obtain ⟨e, heH, hve, hempty⟩ := hnotP hXdisj
    have hv_mem : v ∈ e := Finset.singleton_subset_iff.mp hve
    have hdisjXe : Disjoint X e := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact hempty
    have he_notE : e ∉ E := by
      intro heE
      have hcard_er : (e.erase v).card = r - 1 := by
        rw [Finset.card_erase_of_mem hv_mem, H.edge_card e heH]
      have hne_er : (e.erase v).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hne_er
      have huX : u ∈ X := Finset.mem_biUnion.mpr ⟨e, heE, hu⟩
      have hue : u ∈ e := Finset.mem_of_mem_erase hu
      exact Finset.disjoint_left.mp hdisjXe huX hue
    have hinter_new : ∀ e' ∈ E, e ∩ e' = {v} := by
      intro e' he'
      ext u
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hue, hue'⟩
        by_contra huv
        have huX : u ∈ X :=
          Finset.mem_biUnion.mpr ⟨e', he', Finset.mem_erase.mpr ⟨huv, hue'⟩⟩
        exact Finset.disjoint_left.mp hdisjXe huX hue
      · rintro rfl
        exact ⟨hv_mem, hEv e' he'⟩
    refine ⟨insert e E, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem he_notE, hEcard]
    · exact Finset.insert_subset heH hEsub
    · intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact hv_mem
      · exact hEv e' he'
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · exact hinter_new e₂ he₂'
      · rw [Finset.inter_comm]
        exact hinter_new e₁ he₁'
      · exact hEinter e₁ he₁' e₂ he₂' hne

/-! ### Balanced Hedgehog Upper Bound -/

private lemma balancedHedgehog_ramsey_upper_zero {t : ℕ} (ht : 2 ≤ t) :
    rainbowRamsey 1 (balancedHedgehog t 1) 2 2 ≤ t ^ 3 := by
  classical
  rw [rainbowRamsey_le_iff (by norm_num), isRainbowRamsey_iff]
  let n := t ^ 3
  intro χ
  have h2t : 2 * t ≤ n := by
    have ht2 : 2 ≤ t * t := by nlinarith
    calc 2 * t ≤ (t * t) * t := Nat.mul_le_mul_right t ht2
      _ = t ^ 3 := by ring
  let S : Fin 2 → Finset (Fin n) := fun col =>
    Finset.univ.filter (fun v => χ ⟨{v}, Finset.card_singleton v⟩ = col)
  have hunion : S 0 ∪ S 1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
    exact fin2_eq_zero_or_one (χ ⟨{v}, Finset.card_singleton v⟩)
  have hcard_sum : n ≤ (S 0).card + (S 1).card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (S 0 ∪ S 1).card := by rw [hunion]
      _ ≤ (S 0).card + (S 1).card := Finset.card_union_le _ _
  have hcol_ex : ∃ col : Fin 2, t ≤ (S col).card := by
    by_cases h0 : t ≤ (S 0).card
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  obtain ⟨col, hcol⟩ := hcol_ex
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hcol
  let eY : Fin t ≃ Y :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hYcard])
  let fFun : GeneralizedHedgehogVert t 1 ((1 + 1) / 2) → Fin n := fun x =>
    match x with
    | Sum.inl i => (eY i).1
    | Sum.inr (_, j) => Fin.elim0 j
  have hf_inj : Function.Injective fFun := by
    rintro (i₁ | ⟨_, j₁⟩) (i₂ | ⟨_, j₂⟩) h
    · exact congrArg Sum.inl (eY.injective (Subtype.ext h))
    · exact Fin.elim0 j₂
    · exact Fin.elim0 j₁
    · exact Fin.elim0 j₁
  let f : GeneralizedHedgehogVert t 1 ((1 + 1) / 2) ↪ Fin n := ⟨fFun, hf_inj⟩
  refine ⟨f, ?_⟩
  rw [spansFewColors_iff]
  have hsub : colorSet (balancedHedgehog t 1) χ f ⊆ {col} := by
    intro col' hcol'
    rw [mem_colorSet_iff] at hcol'
    obtain ⟨e, he, rfl⟩ := hcol'
    rw [balancedHedgehog_def, mem_edges_generalizedHedgehog] at he
    obtain ⟨X, rfl⟩ := he
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp X.2
    have hmap : (hedgehogEdge t 1 ((1 + 1) / 2) X).map f = {(eY i).1} := by
      ext z
      simp only [Finset.mem_map, mem_hedgehogEdge_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨x, (⟨j, hj, rfl⟩ | ⟨a, rfl⟩), rfl⟩
        · rw [hi, Finset.mem_singleton] at hj
          subst hj
          rfl
        · exact Fin.elim0 a
      · rintro rfl
        refine ⟨Sum.inl i, Or.inl ⟨i, ?_, rfl⟩, rfl⟩
        rw [hi]
        exact Finset.mem_singleton_self i
    rw [Finset.mem_singleton]
    have hcol_eq : χ ⟨(hedgehogEdge t 1 ((1 + 1) / 2) X).map f, by
        rw [Finset.card_map]; exact card_hedgehogEdge (by omega) X⟩ =
        χ ⟨{(eY i).1}, Finset.card_singleton (eY i).1⟩ := by
      congr 1
      exact Subtype.ext hmap
    rw [hcol_eq]
    have hmemS : (eY i).1 ∈ S col := hYsub (eY i).2
    exact (Finset.mem_filter.mp hmemS).2
  calc (colorSet (balancedHedgehog t 1) χ f).card
      ≤ ({col} : Finset (Fin 2)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton col
    _ < 2 := by norm_num

private lemma piercingNumber_sum_ge {k n : ℕ} (hk : 1 ≤ k)
    (χ : {e : Finset (Fin n) // e.card = 2 * k + 1} → Fin 2)
    (G : Fin 2 → TauCeti.UniformHypergraph (2 * k + 1) (Fin n))
    (hG : ∀ col e, e ∈ (G col).edges ↔ ∃ h : e.card = 2 * k + 1, χ ⟨e, h⟩ = col)
    {e : Finset (Fin n)} (he : e.card = k + 1) :
    n ≤ 2 * k + piercingNumber (G 0) e + piercingNumber (G 1) e := by
  have hlt : e.card < 2 * k + 1 := by omega
  obtain ⟨X₀, hX₀card, hX₀⟩ := exists_min_isPiercingSet (G 0) hlt
  obtain ⟨X₁, hX₁card, hX₁⟩ := exists_min_isPiercingSet (G 1) hlt
  let R := Finset.univ \ (e ∪ X₀ ∪ X₁)
  have hRlt : R.card < k := by
    by_contra hge
    push Not at hge
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
    have hdisj_eB : Disjoint e B := by
      rw [Finset.disjoint_left]
      intro x hxe hxB
      have hxR := (Finset.mem_sdiff.mp (hBsub hxB)).2
      exact hxR (Finset.mem_union_left _ (Finset.mem_union_left _ hxe))
    have hdisj_X₀B : Disjoint X₀ B := by
      rw [Finset.disjoint_left]
      intro x hxX hxB
      have hxR := (Finset.mem_sdiff.mp (hBsub hxB)).2
      exact hxR (Finset.mem_union_left _ (Finset.mem_union_right _ hxX))
    have hdisj_X₁B : Disjoint X₁ B := by
      rw [Finset.disjoint_left]
      intro x hxX hxB
      have hxR := (Finset.mem_sdiff.mp (hBsub hxB)).2
      exact hxR (Finset.mem_union_right _ hxX)
    have heB_card : (e ∪ B).card = 2 * k + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_eB, he, hBcard]
      omega
    rcases fin2_eq_zero_or_one (χ ⟨e ∪ B, heB_card⟩) with hcol | hcol
    · have hmem : e ∪ B ∈ (G 0).edges := (hG 0 _).mpr ⟨heB_card, hcol⟩
      obtain ⟨x, hx⟩ := (isPiercingSet_iff.mp hX₀).2 (e ∪ B) hmem Finset.subset_union_left
      rw [Finset.mem_inter, Finset.mem_union] at hx
      rcases hx.2 with hxe | hxB
      · exact Finset.disjoint_left.mp (isPiercingSet_iff.mp hX₀).1 hx.1 hxe
      · exact Finset.disjoint_left.mp hdisj_X₀B hx.1 hxB
    · have hmem : e ∪ B ∈ (G 1).edges := (hG 1 _).mpr ⟨heB_card, hcol⟩
      obtain ⟨x, hx⟩ := (isPiercingSet_iff.mp hX₁).2 (e ∪ B) hmem Finset.subset_union_left
      rw [Finset.mem_inter, Finset.mem_union] at hx
      rcases hx.2 with hxe | hxB
      · exact Finset.disjoint_left.mp (isPiercingSet_iff.mp hX₁).1 hx.1 hxe
      · exact Finset.disjoint_left.mp hdisj_X₁B hx.1 hxB
  have hRcard : R.card = n - (e ∪ X₀ ∪ X₁).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_fin]
  have hunion_le : (e ∪ X₀ ∪ X₁).card ≤ e.card + X₀.card + X₁.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hle_n : (e ∪ X₀ ∪ X₁).card ≤ n := by
    simpa [Finset.card_fin] using Finset.card_le_univ (e ∪ X₀ ∪ X₁)
  omega

private lemma piercing_row_contradiction {r n s B : ℕ} (hs : 0 < s) (hB : 0 < B)
    (H : TauCeti.UniformHypergraph r (Fin n))
    (base : Fin s → Finset (Fin n)) (hbase : ∀ i, (base i).card < r)
    (ext : Fin s → Fin s → Finset (Fin n))
    (hsub : ∀ i j, base i ⊆ ext i j)
    (hdisj : ∀ i j₁ j₂, j₁ ≠ j₂ → Disjoint (ext i j₁ \ base i) (ext i j₂ \ base i))
    (hdanger : ∀ i, piercingNumber H (base i) < B)
    (R : Finset (Fin s × Fin s)) (hR : ∀ p ∈ R, ext p.1 p.2 ∈ H.edges)
    (hcount : s * B ≤ R.card) : False := by
  classical
  have hrow_sum : R.card =
      ∑ i : Fin s, ((Finset.univ : Finset (Fin s)).filter (fun j => (i, j) ∈ R)).card := by
    have hbi : R = Finset.univ.biUnion (fun i : Fin s =>
        ((Finset.univ : Finset (Fin s)).filter (fun j => (i, j) ∈ R)).image
          (fun j : Fin s => (i, j))) := by
      ext ⟨i, j⟩
      simp
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, hEq⟩ := hp₂
      exact hne (Prod.mk.inj hEq).1.symm
  have hex_i : ∃ i : Fin s, B ≤
      ((Finset.univ : Finset (Fin s)).filter (fun j => (i, j) ∈ R)).card := by
    by_contra hall
    push Not at hall
    have hlt_sum : R.card < s * B := by
      rw [hrow_sum]
      calc ∑ i : Fin s, ((Finset.univ : Finset (Fin s)).filter (fun j => (i, j) ∈ R)).card
          ≤ ∑ _i : Fin s, (B - 1) :=
            Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (hall i))
        _ = s * (B - 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ < s * B := Nat.mul_lt_mul_of_pos_left (by omega) hs
    omega
  obtain ⟨i, hi_card⟩ := hex_i
  set J := (Finset.univ : Finset (Fin s)).filter (fun j => (i, j) ∈ R)
  obtain ⟨X, hXcard, hXP⟩ := exists_min_isPiercingSet H (A := base i) (hbase i)
  have hJ_le_X : J.card ≤ X.card := by
    have hstep : ∀ j ∈ J, 1 ≤ (X ∩ (ext i j \ base i)).card := by
      intro j hj
      have hmemG : ext i j ∈ H.edges := hR (i, j) (Finset.mem_filter.mp hj).2
      obtain ⟨x, hx⟩ := (isPiercingSet_iff.mp hXP).2 (ext i j) hmemG (hsub i j)
      rw [Finset.mem_inter] at hx
      have hxnb : x ∉ base i := Finset.disjoint_left.mp (isPiercingSet_iff.mp hXP).1 hx.1
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_sdiff.mpr ⟨hx.2, hxnb⟩⟩⟩
    calc J.card = ∑ _j ∈ J, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ j ∈ J, (X ∩ (ext i j \ base i)).card := Finset.sum_le_sum hstep
      _ = (J.biUnion (fun j => X ∩ (ext i j \ base i))).card := by
          rw [Finset.card_biUnion]
          intro j₁ _ j₂ _ hne
          exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
            (hdisj i j₁ j₂ hne)
      _ ≤ X.card := Finset.card_le_card (Finset.biUnion_subset.mpr
          (fun _ _ => Finset.inter_subset_left))
  have hd := hdanger i
  omega

private lemma peril_grid_contradiction {k t n s : ℕ} (hk : 1 ≤ k) (ht : 6 * k + 4 ≤ t)
    (hn : n = t ^ (k + 3)) (hs_eq : 2 * t ^ (k + 1) = s)
    (χ : {e : Finset (Fin n) // e.card = 2 * k + 1} → Fin 2)
    (G : Fin 2 → TauCeti.UniformHypergraph (2 * k + 1) (Fin n))
    (hG : ∀ col e, e ∈ (G col).edges ↔ ∃ h : e.card = 2 * k + 1, χ ⟨e, h⟩ = col)
    (G' : Fin 2 → TauCeti.UniformHypergraph (k + 1) (Fin n))
    (hG' : ∀ col e, e ∈ (G' col).edges ↔
      e.card = k + 1 ∧ piercingNumber (G col) e < t ^ (k + 1))
    (hdisj_G' : ∀ e, e ∈ (G' 0).edges → e ∉ (G' 1).edges)
    (v : Fin n)
    (e f : Fin s → Finset (Fin n))
    (he_mem : ∀ i, e i ∈ (G' 0).edges)
    (hf_mem : ∀ j, f j ∈ (G' 1).edges)
    (he_v : ∀ i, v ∈ e i)
    (hf_v : ∀ j, v ∈ f j)
    (he_inter : ∀ i₁ i₂, i₁ ≠ i₂ → e i₁ ∩ e i₂ = {v})
    (hf_inter : ∀ j₁ j₂, j₁ ≠ j₂ → f j₁ ∩ f j₂ = {v}) : False := by
  classical
  have ht_pos : 0 < t := by omega
  have htk1_pos : 0 < t ^ (k + 1) := pow_pos ht_pos (k + 1)
  have hs_pos : 0 < s := by omega
  have he_card : ∀ i, (e i).card = k + 1 := fun i => ((hG' 0 _).mp (he_mem i)).1
  have hf_card : ∀ j, (f j).card = k + 1 := fun j => ((hG' 1 _).mp (hf_mem j)).1
  have hef_card : ∀ i j, k + 2 ≤ (e i ∪ f j).card ∧ (e i ∪ f j).card ≤ 2 * k + 1 := by
    intro i j
    constructor
    · have hne : e i ≠ f j := fun h => hdisj_G' (e i) (he_mem i) (h ▸ hf_mem j)
      have hnot_sub : ¬ f j ⊆ e i := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [he_card i, hf_card j])).symm
      have hssub : e i ⊂ e i ∪ f j := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_union_left, fun heq => hnot_sub ?_⟩
        rw [heq]
        exact Finset.subset_union_right
      have := Finset.card_lt_card hssub
      rw [he_card i] at this
      omega
    · have hv_inter : v ∈ e i ∩ f j := Finset.mem_inter.mpr ⟨he_v i, hf_v j⟩
      have hpos : 1 ≤ (e i ∩ f j).card := Finset.card_pos.mpr ⟨v, hv_inter⟩
      have hadd := Finset.card_union_add_card_inter (e i) (f j)
      rw [he_card i, hf_card j] at hadd
      omega
  set U : Finset (Fin n) := (Finset.univ.biUnion e) ∪ (Finset.univ.biUnion f)
  have hU_sub : U ⊆ insert v ((Finset.univ.biUnion (fun i => (e i).erase v)) ∪
      (Finset.univ.biUnion (fun j => (f j).erase v))) := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · left
        rw [Finset.mem_biUnion] at hx ⊢
        obtain ⟨i, hi, hxi⟩ := hx
        exact ⟨i, hi, Finset.mem_erase.mpr ⟨hxv, hxi⟩⟩
      · right
        rw [Finset.mem_biUnion] at hx ⊢
        obtain ⟨j, hj, hxj⟩ := hx
        exact ⟨j, hj, Finset.mem_erase.mpr ⟨hxv, hxj⟩⟩
  have hU_card : U.card ≤ 1 + 2 * k * s := by
    have hb1 : (Finset.univ.biUnion (fun i : Fin s => (e i).erase v)).card ≤ s * k := by
      calc (Finset.univ.biUnion (fun i : Fin s => (e i).erase v)).card
          ≤ ∑ i : Fin s, ((e i).erase v).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin s, k := Finset.sum_congr rfl (fun i _ => by
            rw [Finset.card_erase_of_mem (he_v i), he_card i]; omega)
        _ = s * k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hb2 : (Finset.univ.biUnion (fun j : Fin s => (f j).erase v)).card ≤ s * k := by
      calc (Finset.univ.biUnion (fun j : Fin s => (f j).erase v)).card
          ≤ ∑ j : Fin s, ((f j).erase v).card := Finset.card_biUnion_le
        _ = ∑ _j : Fin s, k := Finset.sum_congr rfl (fun j _ => by
            rw [Finset.card_erase_of_mem (hf_v j), hf_card j]; omega)
        _ = s * k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have h1 := Finset.card_le_card hU_sub
    have h2 := Finset.card_insert_le v ((Finset.univ.biUnion (fun i => (e i).erase v)) ∪
      (Finset.univ.biUnion (fun j => (f j).erase v)))
    have h3 := Finset.card_union_le
      (Finset.univ.biUnion (fun i : Fin s => (e i).erase v))
      (Finset.univ.biUnion (fun j : Fin s => (f j).erase v))
    have hmul : s * k + s * k = 2 * k * s := by ring
    omega
  have hrem_card : s * (k - 1) ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_fin]
    have hbig : 1 + 6 * k * t ^ (k + 1) ≤ n := by
      have hpow : t ^ (k + 3) = t ^ 2 * t ^ (k + 1) := by ring
      have ht2 : 6 * k + 1 ≤ t ^ 2 := by nlinarith
      have hmul : (6 * k + 1) * t ^ (k + 1) ≤ t ^ 2 * t ^ (k + 1) :=
        Nat.mul_le_mul_right _ ht2
      have h1_le : 1 ≤ t ^ (k + 1) := htk1_pos
      have hexp : (6 * k + 1) * t ^ (k + 1) = 6 * k * t ^ (k + 1) + t ^ (k + 1) := by ring
      rw [hn]
      omega
    have hsk : 1 + 2 * k * s + s * (k - 1) ≤ 1 + 6 * k * t ^ (k + 1) := by
      have hle : s * (k - 1) ≤ s * k := Nat.mul_le_mul_left s (Nat.sub_le k 1)
      have heq : 2 * k * s + s * k = 6 * k * t ^ (k + 1) := by rw [← hs_eq]; ring
      omega
    omega
  obtain ⟨A, hAsub, hAcard, hAdisj⟩ := exists_disjoint_family (Finset.univ \ U) s (k - 1) hrem_card
  let idx : Fin s → Fin s → Fin s := fun i j => ⟨(i.val + j.val) % s, Nat.mod_lt _ hs_pos⟩
  have hP_ex : ∀ i j : Fin s, ∃ P : Finset (Fin n),
      P ⊆ A (idx i j) ∧ P.card = 2 * k + 1 - (e i ∪ f j).card := by
    intro i j
    apply Finset.exists_subset_card_eq
    rw [hAcard]
    have := (hef_card i j).1
    omega
  choose P hPsub hPcard using hP_ex
  have hPdisjU : ∀ i j, Disjoint U (P i j) := fun i j =>
    Disjoint.mono_right ((hPsub i j).trans (hAsub (idx i j))) Finset.disjoint_sdiff
  let g : Fin s → Fin s → Finset (Fin n) := fun i j => (e i ∪ f j) ∪ P i j
  have hg_card : ∀ i j, (g i j).card = 2 * k + 1 := by
    intro i j
    have hefU : e i ∪ f j ⊆ U := by
      refine Finset.union_subset ?_ ?_
      · exact (Finset.subset_biUnion_of_mem e (Finset.mem_univ i)).trans Finset.subset_union_left
      · exact (Finset.subset_biUnion_of_mem f (Finset.mem_univ j)).trans Finset.subset_union_right
    have hdisj : Disjoint (e i ∪ f j) (P i j) :=
      Disjoint.mono_left hefU (hPdisjU i j)
    rw [Finset.card_union_of_disjoint hdisj, hPcard i j]
    have := (hef_card i j).2
    omega
  have hg_disj_row : ∀ i j₁ j₂, j₁ ≠ j₂ → Disjoint (g i j₁ \ e i) (g i j₂ \ e i) := by
    intro i j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_sdiff] at hx₁ hx₂
    have hx1' : x ∈ f j₁ ∨ x ∈ P i j₁ := by
      have hmem := hx₁.1
      simp only [g, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact (hx₁.2 h).elim
      · exact Or.inl h
      · exact Or.inr h
    have hx2' : x ∈ f j₂ ∨ x ∈ P i j₂ := by
      have hmem := hx₂.1
      simp only [g, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact (hx₂.2 h).elim
      · exact Or.inl h
      · exact Or.inr h
    have hfU : ∀ j, f j ⊆ U := fun j =>
      (Finset.subset_biUnion_of_mem f (Finset.mem_univ j)).trans Finset.subset_union_right
    rcases hx1' with hxf₁ | hxP₁ <;> rcases hx2' with hxf₂ | hxP₂
    · have hxv : x ∈ f j₁ ∩ f j₂ := Finset.mem_inter.mpr ⟨hxf₁, hxf₂⟩
      rw [hf_inter j₁ j₂ hne, Finset.mem_singleton] at hxv
      exact hx₁.2 (hxv ▸ he_v i)
    · exact Finset.disjoint_left.mp (hPdisjU i j₂) (hfU j₁ hxf₁) hxP₂
    · exact Finset.disjoint_left.mp (hPdisjU i j₁) (hfU j₂ hxf₂) hxP₁
    · have hidx_ne : idx i j₁ ≠ idx i j₂ := fun heq =>
        hne (add_mod_inj_right (congrArg Fin.val heq))
      exact Finset.disjoint_left.mp (hAdisj _ _ hidx_ne) (hPsub i j₁ hxP₁) (hPsub i j₂ hxP₂)
  have hg_disj_col : ∀ j i₁ i₂, i₁ ≠ i₂ → Disjoint (g i₁ j \ f j) (g i₂ j \ f j) := by
    intro j i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_sdiff] at hx₁ hx₂
    have hx1' : x ∈ e i₁ ∨ x ∈ P i₁ j := by
      have hmem := hx₁.1
      simp only [g, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact Or.inl h
      · exact (hx₁.2 h).elim
      · exact Or.inr h
    have hx2' : x ∈ e i₂ ∨ x ∈ P i₂ j := by
      have hmem := hx₂.1
      simp only [g, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact Or.inl h
      · exact (hx₂.2 h).elim
      · exact Or.inr h
    have heU : ∀ i, e i ⊆ U := fun i =>
      (Finset.subset_biUnion_of_mem e (Finset.mem_univ i)).trans Finset.subset_union_left
    rcases hx1' with hxe₁ | hxP₁ <;> rcases hx2' with hxe₂ | hxP₂
    · have hxv : x ∈ e i₁ ∩ e i₂ := Finset.mem_inter.mpr ⟨hxe₁, hxe₂⟩
      rw [he_inter i₁ i₂ hne, Finset.mem_singleton] at hxv
      exact hx₁.2 (hxv ▸ hf_v j)
    · exact Finset.disjoint_left.mp (hPdisjU i₂ j) (heU i₁ hxe₁) hxP₂
    · exact Finset.disjoint_left.mp (hPdisjU i₁ j) (heU i₂ hxe₂) hxP₁
    · have hidx_ne : idx i₁ j ≠ idx i₂ j := by
        intro heq
        have hval : (j.val + i₁.val) % s = (j.val + i₂.val) % s := by
          simpa [idx, Nat.add_comm] using congrArg Fin.val heq
        exact hne (add_mod_inj_right hval)
      exact Finset.disjoint_left.mp (hAdisj _ _ hidx_ne) (hPsub i₁ j hxP₁) (hPsub i₂ j hxP₂)
  set R0 := (Finset.univ : Finset (Fin s × Fin s)).filter
    (fun p => χ ⟨g p.1 p.2, hg_card p.1 p.2⟩ = 0)
  set R1 := (Finset.univ : Finset (Fin s × Fin s)).filter
    (fun p => χ ⟨g p.1 p.2, hg_card p.1 p.2⟩ = 1)
  have hR_union : R0 ∪ R1 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, R0, R1]
    exact fin2_eq_zero_or_one (χ ⟨g p.1 p.2, hg_card p.1 p.2⟩)
  have hR_sum : s * s ≤ R0.card + R1.card := by
    calc s * s = (Finset.univ : Finset (Fin s × Fin s)).card := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ = (R0 ∪ R1).card := by rw [hR_union]
      _ ≤ R0.card + R1.card := Finset.card_union_le _ _
  have hhalf : s * t ^ (k + 1) ≤ R0.card ∨ s * t ^ (k + 1) ≤ R1.card := by
    have hss : s * s = 2 * (s * t ^ (k + 1)) := by
      have : s * (2 * t ^ (k + 1)) = 2 * (s * t ^ (k + 1)) := by ring
      rwa [hs_eq] at this
    omega
  rcases hhalf with h0 | h1
  · exact piercing_row_contradiction hs_pos htk1_pos (G 0) e (fun i => by rw [he_card i]; omega)
      g (fun _ _ => Finset.subset_union_left.trans Finset.subset_union_left) hg_disj_row
      (fun i => ((hG' 0 _).mp (he_mem i)).2) R0
      (fun p hp => (hG 0 _).mpr ⟨hg_card p.1 p.2, (Finset.mem_filter.mp hp).2⟩) h0
  · set R1' := R1.image Prod.swap
    have hR1'_card : R1'.card = R1.card :=
      Finset.card_image_of_injective R1 (fun _ _ h =>
        Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    exact piercing_row_contradiction hs_pos htk1_pos (G 1) f (fun j => by rw [hf_card j]; omega)
      (fun j i => g i j) (fun _ _ => Finset.subset_union_right.trans Finset.subset_union_left)
      hg_disj_col (fun j => ((hG' 1 _).mp (hf_mem j)).2) R1'
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact (hG 1 _).mpr ⟨hg_card q.1 q.2, (Finset.mem_filter.mp hq).2⟩)
      (hR1'_card ▸ h1)

private lemma peril_bound {k t n : ℕ} (hk : 1 ≤ k) (ht : 6 * k + 4 ≤ t)
    (hn : n = t ^ (k + 3))
    (χ : {e : Finset (Fin n) // e.card = 2 * k + 1} → Fin 2)
    (G : Fin 2 → TauCeti.UniformHypergraph (2 * k + 1) (Fin n))
    (hG : ∀ col e, e ∈ (G col).edges ↔ ∃ h : e.card = 2 * k + 1, χ ⟨e, h⟩ = col)
    (G' : Fin 2 → TauCeti.UniformHypergraph (k + 1) (Fin n))
    (hG' : ∀ col e, e ∈ (G' col).edges ↔
      e.card = k + 1 ∧ piercingNumber (G col) e < t ^ (k + 1))
    (hdisj_G' : ∀ e, e ∈ (G' 0).edges → e ∉ (G' 1).edges)
    (v : Fin n) :
    piercingNumber (G' 0) {v} ≤ 2 * k * t ^ (k + 1) ∨
      piercingNumber (G' 1) {v} ≤ 2 * k * t ^ (k + 1) := by
  classical
  generalize hs_eq : 2 * t ^ (k + 1) = s
  by_contra hboth
  push Not at hboth
  obtain ⟨hτ0, hτ1⟩ := hboth
  have hτ0' : ((k + 1) - 1) * s ≤ piercingNumber (G' 0) {v} := by
    have : ((k + 1) - 1) * s = 2 * k * t ^ (k + 1) := by
      rw [← hs_eq, Nat.add_sub_cancel]; ring
    omega
  have hτ1' : ((k + 1) - 1) * s ≤ piercingNumber (G' 1) {v} := by
    have : ((k + 1) - 1) * s = 2 * k * t ^ (k + 1) := by
      rw [← hs_eq, Nat.add_sub_cancel]; ring
    omega
  obtain ⟨E₀, hE₀card, hE₀sub, hE₀v, hE₀inter⟩ :=
    exists_sunflower_of_piercingNumber (G' 0) v (by omega) hτ0'
  obtain ⟨E₁, hE₁card, hE₁sub, hE₁v, hE₁inter⟩ :=
    exists_sunflower_of_piercingNumber (G' 1) v (by omega) hτ1'
  let eEqv : Fin s ≃ E₀ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hE₀card])
  let fEqv : Fin s ≃ E₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hE₁card])
  exact peril_grid_contradiction hk ht hn hs_eq χ G hG G' hG' hdisj_G' v
    (fun i => (eEqv i).1) (fun j => (fEqv j).1)
    (fun i => hE₀sub (eEqv i).2) (fun j => hE₁sub (fEqv j).2)
    (fun i => hE₀v _ (eEqv i).2) (fun j => hE₁v _ (fEqv j).2)
    (fun i₁ i₂ hne => hE₀inter _ (eEqv i₁).2 _ (eEqv i₂).2
      (fun h => hne (eEqv.injective (Subtype.ext h))))
    (fun j₁ j₂ hne => hE₁inter _ (fEqv j₁).2 _ (fEqv j₂).2
      (fun h => hne (fEqv.injective (Subtype.ext h))))

private lemma exists_indep_body {r n t B : ℕ} (hr : 2 ≤ r)
    (H : TauCeti.UniformHypergraph r (Fin n)) (X : Finset (Fin n))
    (hX : ∀ v ∈ X, piercingNumber H {v} ≤ B)
    (hsize : t * (B + 1) ≤ X.card) :
    ∃ y : Fin t ↪ Fin n, ∀ e ∈ H.edges, ¬ (e ⊆ Finset.univ.map y) := by
  classical
  have hP_ex : ∀ v : Fin n, ∃ P : Finset (Fin n),
      P.card = piercingNumber H {v} ∧ IsPiercingSet H {v} P := fun v =>
    exists_min_isPiercingSet H (by simp; omega)
  let P : Fin n → Finset (Fin n) := fun v => (hP_ex v).choose
  have hPcard : ∀ v, (P v).card = piercingNumber H {v} := fun v => (hP_ex v).choose_spec.1
  have hPset : ∀ v, IsPiercingSet H {v} (P v) := fun v => (hP_ex v).choose_spec.2
  suffices ∀ m ≤ t, ∃ y : Fin m ↪ Fin n,
      (∀ i : Fin m, y i ∈ X) ∧ (∀ i j : Fin m, i < j → y j ∉ P (y i)) by
    obtain ⟨y, -, hord⟩ := this t le_rfl
    refine ⟨y, fun e he hsub => ?_⟩
    have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    let I : Finset (Fin t) := Finset.univ.filter (fun i => y i ∈ e)
    have hI_ne : I.Nonempty := by
      obtain ⟨x, hx⟩ := he_ne
      have hxm := hsub hx
      rw [Finset.mem_map] at hxm
      obtain ⟨i, -, rfl⟩ := hxm
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩⟩
    let i₀ := I.min' hI_ne
    have hi₀_mem : y i₀ ∈ e := (Finset.mem_filter.mp (Finset.min'_mem I hI_ne)).2
    obtain ⟨w, hw⟩ := (isPiercingSet_iff.mp (hPset (y i₀))).2 e he
      (Finset.singleton_subset_iff.mpr hi₀_mem)
    rw [Finset.mem_inter] at hw
    have hwm := hsub hw.2
    rw [Finset.mem_map] at hwm
    obtain ⟨j, -, rfl⟩ := hwm
    have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw.2⟩
    have hle : i₀ ≤ j := Finset.min'_le I j hjI
    have hne : j ≠ i₀ := by
      intro hji
      subst hji
      exact Finset.disjoint_left.mp (isPiercingSet_iff.mp (hPset (y i₀))).1
        hw.1 (Finset.mem_singleton_self _)
    exact hord i₀ j (lt_of_le_of_ne hle hne.symm) hw.1
  intro m hm
  induction m with
  | zero =>
    exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨y, hyX, hyOrd⟩ := ih (by omega)
    let F : Finset (Fin n) := (Finset.univ.map y) ∪ (Finset.univ.biUnion (fun i : Fin m => P (y i)))
    have hFcard : F.card ≤ m * (B + 1) := by
      have hbi : (Finset.univ.biUnion (fun i : Fin m => P (y i))).card ≤ m * B := by
        calc (Finset.univ.biUnion (fun i : Fin m => P (y i))).card
            ≤ ∑ i : Fin m, (P (y i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum (fun i _ => by
              rw [hPcard (y i)]; exact hX (y i) (hyX i))
          _ = m * B := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hu : F.card ≤ (Finset.univ.map y).card +
          (Finset.univ.biUnion (fun i : Fin m => P (y i))).card :=
        Finset.card_union_le _ _
      rw [Finset.card_map, Finset.card_fin] at hu
      have hring : m + m * B = m * (B + 1) := by ring
      omega
    have hFlt : F.card < X.card := by
      have hm1 : m * (B + 1) < (m + 1) * (B + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmt : (m + 1) * (B + 1) ≤ t * (B + 1) := Nat.mul_le_mul_right _ hm
      omega
    have hne : (X \ F).Nonempty := Finset.sdiff_nonempty.mpr (fun h => by
      have := Finset.card_le_card h; omega)
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_sdiff] at hv
    have hv_not_map : v ∉ Finset.univ.map y := fun h => hv.2 (Finset.mem_union_left _ h)
    have hv_not_P : ∀ i : Fin m, v ∉ P (y i) := fun i h =>
      hv.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))
    let y'Fun : Fin (m + 1) → Fin n := fun i =>
      if h : i.val < m then y ⟨i.val, h⟩ else v
    have hy'_inj : Function.Injective y'Fun := by
      intro i₁ i₂ heq
      simp only [y'Fun] at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact Fin.ext (congrArg (fun x : Fin m => x.val) (y.injective heq))
      · exact (hv_not_map (heq ▸ Finset.mem_map.mpr
          ⟨⟨i₁.val, h₁⟩, Finset.mem_univ _, rfl⟩)).elim
      · exact (hv_not_map (heq.symm ▸ Finset.mem_map.mpr
          ⟨⟨i₂.val, h₂⟩, Finset.mem_univ _, rfl⟩)).elim
      · exact Fin.ext (by omega)
    refine ⟨⟨y'Fun, hy'_inj⟩, ?_, ?_⟩
    · intro i
      simp only [Function.Embedding.coeFn_mk, y'Fun]
      split_ifs with h
      · exact hyX ⟨i.val, h⟩
      · exact hv.1
    · intro i j hij
      simp only [Function.Embedding.coeFn_mk, y'Fun]
      have hi : i.val < m := by omega
      split_ifs with hj
      · exact hyOrd ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · exact hv_not_P ⟨i.val, hi⟩

private lemma exists_hedgehog_priv {k t n : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (G : TauCeti.UniformHypergraph (2 * k + 1) (Fin n))
    (y : Fin t ↪ Fin n)
    (hτ : ∀ X : {X : Finset (Fin t) // X.card = k + 1},
      t ^ (k + 1) ≤ piercingNumber G (X.1.map y)) :
    ∃ priv : {X : Finset (Fin t) // X.card = k + 1} → Finset (Fin n),
      (∀ X, (priv X).card = k) ∧
      (∀ X, Disjoint (priv X) (Finset.univ.map y)) ∧
      (∀ X₁ X₂, X₁ ≠ X₂ → Disjoint (priv X₁) (priv X₂)) ∧
      (∀ X, (X.1.map y) ∪ priv X ∈ G.edges) := by
  classical
  let Y := Finset.univ.map y
  let M := t.choose (k + 1)
  have hYcard : Y.card = t := by rw [Finset.card_map, Finset.card_fin]
  let enum : Fin M ≃ {X : Finset (Fin t) // X.card = k + 1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_subtype_card_eq])
  have hbound : t + k * M ≤ t ^ (k + 1) := hedgehog_vert_bound hk ht
  suffices ∀ m (hm : m ≤ M), ∃ priv : Fin m → Finset (Fin n),
      (∀ i : Fin m, (priv i).card = k) ∧
      (∀ i : Fin m, Disjoint (priv i) Y) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (priv i) (priv j)) ∧
      (∀ i : Fin m, ((enum ⟨i.val, lt_of_lt_of_le i.isLt hm⟩).1.map y) ∪ priv i ∈ G.edges) by
    obtain ⟨priv, hcard, hdisjY, hdisj, hedge⟩ := this M le_rfl
    refine ⟨fun X => priv (enum.symm X), ?_, ?_, ?_, ?_⟩
    · intro X; exact hcard (enum.symm X)
    · intro X; exact hdisjY (enum.symm X)
    · intro X₁ X₂ hne; exact hdisj _ _ (fun h => hne (enum.symm.injective h))
    · intro X
      have h := hedge (enum.symm X)
      simpa [Fin.eta, Equiv.apply_symm_apply] using h
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨priv, hcard, hdisjY, hdisj, hedge⟩ := ih (by omega)
    let Xcur := enum ⟨m, by omega⟩
    let ecur := Xcur.1.map y
    have hecur_sub : ecur ⊆ Y := Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hecur_card : ecur.card = k + 1 := by rw [Finset.card_map, Xcur.2]
    let U : Finset (Fin n) := (Y \ ecur) ∪ Finset.univ.biUnion priv
    have hUdisj : Disjoint U ecur := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro i _
      exact Disjoint.mono_right hecur_sub (hdisjY i)
    have hUcard : U.card < t ^ (k + 1) := by
      have hbi : (Finset.univ.biUnion priv).card ≤ m * k := by
        calc (Finset.univ.biUnion priv).card
            ≤ ∑ i : Fin m, (priv i).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin m, k := Finset.sum_congr rfl (fun i _ => hcard i)
          _ = m * k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hsdiff : (Y \ ecur).card ≤ t := by
        calc (Y \ ecur).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
          _ = t := hYcard
      have hu : U.card ≤ (Y \ ecur).card + (Finset.univ.biUnion priv).card :=
        Finset.card_union_le _ _
      have hmk : m * k < k * M := by
        have h1 : m * k + k = (m + 1) * k := by ring
        have h2 : (m + 1) * k ≤ M * k := Nat.mul_le_mul_right k hm
        have h3 : M * k = k * M := Nat.mul_comm M k
        omega
      omega
    have hnotP : ¬ IsPiercingSet G ecur U := fun hP => by
      have h1 := piercingNumber_le_card hP
      have h2 : t ^ (k + 1) ≤ piercingNumber G ecur := hτ Xcur
      omega
    rw [isPiercingSet_iff] at hnotP
    push Not at hnotP
    obtain ⟨enew, henewG, hecur_new, hempty⟩ := hnotP hUdisj
    have hdisjUe : Disjoint U enew := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact hempty
    let Pnew := enew \ ecur
    have hPnew_card : Pnew.card = k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hecur_new,
        G.edge_card enew henewG, hecur_card]
      omega
    have hPnew_disjY : Disjoint Pnew Y := by
      rw [Finset.disjoint_left]
      intro x hxP hxY
      rw [Finset.mem_sdiff] at hxP
      have hxU : x ∈ U := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxY, hxP.2⟩)
      exact Finset.disjoint_left.mp hdisjUe hxU hxP.1
    have hPnew_disj : ∀ i : Fin m, Disjoint Pnew (priv i) := by
      intro i
      rw [Finset.disjoint_left]
      intro x hxP hxp
      have hxU : x ∈ U := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxp⟩)
      exact Finset.disjoint_left.mp hdisjUe hxU (Finset.mem_sdiff.mp hxP).1
    have hunion_eq : ecur ∪ Pnew = enew := Finset.union_sdiff_of_subset hecur_new
    let priv' : Fin (m + 1) → Finset (Fin n) := fun i =>
      if h : i.val < m then priv ⟨i.val, h⟩ else Pnew
    refine ⟨priv', ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [priv']
      split_ifs with h
      · exact hcard ⟨i.val, h⟩
      · exact hPnew_card
    · intro i
      simp only [priv']
      split_ifs with h
      · exact hdisjY ⟨i.val, h⟩
      · exact hPnew_disjY
    · intro i j hne
      simp only [priv']
      split_ifs with hi hj hj
      · exact hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩
          (fun h => hne (Fin.ext (congrArg (fun x : Fin m => x.val) h)))
      · exact (hPnew_disj ⟨i.val, hi⟩).symm
      · exact hPnew_disj ⟨j.val, hj⟩
      · exact (hne (Fin.ext (by omega))).elim
    · intro i
      simp only [priv']
      split_ifs with hi
      · exact hedge ⟨i.val, hi⟩
      · have him : i.val = m := by omega
        have heq : enum ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = Xcur := by
          congr 1
          exact Fin.ext him
        rw [heq]
        change ecur ∪ Pnew ∈ G.edges
        rw [hunion_eq]
        exact henewG

/-- For every `k : ℕ`, there exists `t₀` such that for all `t ≥ t₀`, the two-colour Ramsey
number of the `(2 * k + 1)`-uniform balanced hedgehog $\hat{H}_t^{(2k+1)}$ is at most
$t^{k+3}$. -/
theorem balancedHedgehog_ramsey_upper (k : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      rainbowRamsey (2 * k + 1) (balancedHedgehog t (2 * k + 1)) 2 2 ≤ t ^ (k + 3) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨2, fun t ht => balancedHedgehog_ramsey_upper_zero ht⟩
  · refine ⟨6 * k + 4, fun t ht => ?_⟩
    rw [balancedHedgehog_def]
    rw [rainbowRamsey_generalizedHedgehog_congr
      (by omega : ((2 * k + 1) + 1) / 2 = k + 1) (by omega) (by omega)]
    rw [rainbowRamsey_le_iff (by norm_num), isRainbowRamsey_iff]
    let n := t ^ (k + 3)
    intro χ
    let G : Fin 2 → TauCeti.UniformHypergraph (2 * k + 1) (Fin n) := fun col =>
      { edges := (Finset.univ.powersetCard (2 * k + 1)).filter
          (fun e => if h : e.card = 2 * k + 1 then χ ⟨e, h⟩ = col else False)
        edge_card := fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
    have hG : ∀ col e, e ∈ (G col).edges ↔ ∃ h : e.card = 2 * k + 1, χ ⟨e, h⟩ = col := by
      intro col e
      simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hc, h⟩
        split_ifs at h
        exact ⟨hc, h⟩
      · rintro ⟨hc, h⟩
        refine ⟨hc, ?_⟩
        split_ifs
        exact h
    let G' : Fin 2 → TauCeti.UniformHypergraph (k + 1) (Fin n) := fun col =>
      { edges := (Finset.univ.powersetCard (k + 1)).filter
          (fun e => piercingNumber (G col) e < t ^ (k + 1))
        edge_card := fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
    have hG' : ∀ col e, e ∈ (G' col).edges ↔
        e.card = k + 1 ∧ piercingNumber (G col) e < t ^ (k + 1) := by
      intro col e
      simp only [G', Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hdisj_G' : ∀ e, e ∈ (G' 0).edges → e ∉ (G' 1).edges := by
      intro e he0 he1
      obtain ⟨hecard, h0⟩ := (hG' 0 e).mp he0
      obtain ⟨-, h1⟩ := (hG' 1 e).mp he1
      have hsum := piercingNumber_sum_ge hk χ G hG hecard
      have hpow : t ^ (k + 3) = t ^ 2 * t ^ (k + 1) := by ring
      have ht2 : 3 ≤ t ^ 2 := by nlinarith
      have htk : 2 * k ≤ t ^ (k + 1) := by
        have ht_le : t ≤ t ^ (k + 1) := le_self_pow₀ (by omega) (by omega)
        omega
      have hmul : 3 * t ^ (k + 1) ≤ t ^ 2 * t ^ (k + 1) := Nat.mul_le_mul_right _ ht2
      have : 2 * k + 2 * t ^ (k + 1) ≤ n := by
        change 2 * k + 2 * t ^ (k + 1) ≤ t ^ (k + 3)
        omega
      omega
    let Xof : Fin 2 → Finset (Fin n) := fun col =>
      Finset.univ.filter (fun v => piercingNumber (G' col) {v} ≤ 2 * k * t ^ (k + 1))
    have hXunion : Xof 0 ∪ Xof 1 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Xof]
      exact peril_bound hk ht rfl χ G hG G' hG' hdisj_G' v
    have hXsum : n ≤ (Xof 0).card + (Xof 1).card := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = (Xof 0 ∪ Xof 1).card := by rw [hXunion]
        _ ≤ (Xof 0).card + (Xof 1).card := Finset.card_union_le _ _
    have hcol_ex : ∃ col : Fin 2, n ≤ 2 * (Xof col).card := by
      by_cases h0 : n ≤ 2 * (Xof 0).card
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    obtain ⟨col, hcol_card⟩ := hcol_ex
    have hsize : t * (2 * k * t ^ (k + 1) + 1) ≤ (Xof col).card := by
      have h2size : 2 * (t * (2 * k * t ^ (k + 1) + 1)) ≤ n := by
        have hpow : t ^ (k + 3) = t * t ^ (k + 2) := by ring
        have hpow2 : t ^ (k + 2) = t * t ^ (k + 1) := by ring
        have ht_le : t ≤ t ^ (k + 2) := le_self_pow₀ (by omega) (by omega)
        have hmul : (4 * k + 2) * t ^ (k + 2) ≤ t * t ^ (k + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : 2 * (t * (2 * k * t ^ (k + 1) + 1)) = 4 * k * t ^ (k + 2) + 2 * t := by
          rw [hpow2]; ring
        change 2 * (t * (2 * k * t ^ (k + 1) + 1)) ≤ t ^ (k + 3)
        rw [hexp, hpow]
        have h42 : (4 * k + 2) * t ^ (k + 2) = 4 * k * t ^ (k + 2) + 2 * t ^ (k + 2) := by ring
        omega
      omega
    obtain ⟨y, hy_indep⟩ := exists_indep_body (by omega : 2 ≤ k + 1) (G' col) (Xof col)
      (fun v hv => (Finset.mem_filter.mp hv).2) hsize
    have hτ_body : ∀ X : {X : Finset (Fin t) // X.card = k + 1},
        t ^ (k + 1) ≤ piercingNumber (G col) (X.1.map y) := by
      intro X
      by_contra hlt
      push Not at hlt
      have hmem : X.1.map y ∈ (G' col).edges :=
        (hG' col _).mpr ⟨by rw [Finset.card_map, X.2], hlt⟩
      exact hy_indep (X.1.map y) hmem (Finset.map_subset_map.mpr (Finset.subset_univ _))
    obtain ⟨priv, hpriv_card, hpriv_disjY, hpriv_disj, hpriv_edge⟩ :=
      exists_hedgehog_priv hk (by omega : 2 ≤ t) (G col) y hτ_body
    let pEqv : ∀ X : {X : Finset (Fin t) // X.card = k + 1},
        Fin ((2 * k + 1) - (k + 1)) ≃ priv X := fun X =>
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_coe, hpriv_card X]; omega)
    let fFun : GeneralizedHedgehogVert t (2 * k + 1) (k + 1) → Fin n := fun x =>
      match x with
      | Sum.inl i => y i
      | Sum.inr (X, j) => (pEqv X j).1
    have hf_inj : Function.Injective fFun := by
      rintro (i₁ | ⟨X₁, j₁⟩) (i₂ | ⟨X₂, j₂⟩) h
      · exact congrArg Sum.inl (y.injective h)
      · dsimp only [fFun] at h
        have hy_mem : y i₁ ∈ Finset.univ.map y :=
          Finset.mem_map.mpr ⟨i₁, Finset.mem_univ _, rfl⟩
        exact (Finset.disjoint_left.mp (hpriv_disjY X₂) (pEqv X₂ j₂).2 (h ▸ hy_mem)).elim
      · dsimp only [fFun] at h
        have hy_mem : y i₂ ∈ Finset.univ.map y :=
          Finset.mem_map.mpr ⟨i₂, Finset.mem_univ _, rfl⟩
        exact (Finset.disjoint_left.mp (hpriv_disjY X₁) (pEqv X₁ j₁).2 (h.symm ▸ hy_mem)).elim
      · dsimp only [fFun] at h
        have hXeq : X₁ = X₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hpriv_disj X₁ X₂ hne)
            (pEqv X₁ j₁).2 (h.symm ▸ (pEqv X₂ j₂).2)
        subst hXeq
        exact congrArg (fun j => Sum.inr (X₁, j)) ((pEqv X₁).injective (Subtype.ext h))
    let f : GeneralizedHedgehogVert t (2 * k + 1) (k + 1) ↪ Fin n := ⟨fFun, hf_inj⟩
    refine ⟨f, ?_⟩
    rw [spansFewColors_iff]
    have hsub : colorSet (generalizedHedgehog t (2 * k + 1) (k + 1) (by omega)) χ f ⊆ {col} := by
      intro col' hcol'
      rw [mem_colorSet_iff] at hcol'
      obtain ⟨eH, heH, rfl⟩ := hcol'
      rw [mem_edges_generalizedHedgehog] at heH
      obtain ⟨X, rfl⟩ := heH
      have hmap : (hedgehogEdge t (2 * k + 1) (k + 1) X).map f = (X.1.map y) ∪ priv X := by
        ext z
        simp only [Finset.mem_map, mem_hedgehogEdge_iff, Finset.mem_union]
        constructor
        · rintro ⟨x, (⟨i, hi, rfl⟩ | ⟨j, rfl⟩), rfl⟩
          · exact Or.inl ⟨i, hi, rfl⟩
          · exact Or.inr (pEqv X j).2
        · rintro (⟨i, hi, rfl⟩ | hz)
          · exact ⟨Sum.inl i, Or.inl ⟨i, hi, rfl⟩, rfl⟩
          · let j := (pEqv X).symm ⟨z, hz⟩
            refine ⟨Sum.inr (X, j), Or.inr ⟨j, rfl⟩, ?_⟩
            exact congrArg Subtype.val ((pEqv X).apply_symm_apply ⟨z, hz⟩)
      obtain ⟨hcard_u, hχ_u⟩ := (hG col _).mp (hpriv_edge X)
      rw [Finset.mem_singleton]
      have hEq : χ ⟨(hedgehogEdge t (2 * k + 1) (k + 1) X).map f, by
          rw [Finset.card_map]; exact card_hedgehogEdge (by omega) X⟩ =
          χ ⟨(X.1.map y) ∪ priv X, hcard_u⟩ := by
        congr 1
        exact Subtype.ext hmap
      rw [hEq, hχ_u]
    calc (colorSet (generalizedHedgehog t (2 * k + 1) (k + 1) (by omega)) χ f).card
        ≤ ({col} : Finset (Fin 2)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton col
      _ < 2 := by norm_num

end Papers.arxiv_2202_14032

end
