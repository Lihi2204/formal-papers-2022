module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs

/-!
# Greedy Algorithms for Computable and Continuous `Δ`-Regular Graphs

This module proves that every greedy LCL on `Δ`-regular graphs admits computable solutions on all
computable `Δ`-regular graphs (`prop:greedytocomp`) and continuous solutions on all continuous
truly `Δ`-regular graphs (`prop:greedytocts`), without requiring acyclicity. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Local Greedy Extension on `Δ` Ports -/

private lemma nonempty_of_isGreedySet {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} {S : Set Λ} (hS : IsGreedySet hΔ P S) : Nonempty Λ := by
  rw [isGreedySet_iff] at hS
  obtain ⟨c, -, -, -⟩ := hS 0 (Nat.zero_le Δ) Fin.elim0 (fun i ↦ Fin.elim0 i)
  exact ⟨c ⟨(none, regStarPortEdge none ⟨0, by omega⟩), regStar_inc_port hΔ 0 _ none _⟩⟩

private lemma exists_greedy_port_extension {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} {S : Set Λ} (hS : IsGreedySet hΔ P S)
    (pre : Fin Δ → Option Λ) (hpre : ∀ p σ, pre p = some σ → σ ∈ S) :
    ∃ out : Fin Δ → Λ,
      (Finset.univ : Finset (Fin Δ)).val.map out ∈ P.V ∧
      (∀ p σ, pre p = some σ → ({out p, σ} : Multiset Λ) ∈ P.E) ∧
      (∀ p, pre p = none → out p ∈ S) := by
  classical
  let A : Finset (Fin Δ) := Finset.univ.filter fun p ↦ (pre p).isSome
  let k : ℕ := A.card
  have hk : k ≤ Δ := by
    calc A.card ≤ (Finset.univ : Finset (Fin Δ)).card := Finset.card_le_univ A
      _ = Δ := Finset.card_fin Δ
  let eA : Fin k ≃ A := (A.orderIsoOfFin rfl).toEquiv
  let B : Finset (Fin Δ) := Finset.univ \ A
  have hBcard : Fintype.card {j : Fin Δ // k ≤ j.val} = B.card := by
    have hcard_sub : Fintype.card {j : Fin Δ // k ≤ j.val} = Δ - k := by
      have h1 : (Finset.univ.filter (fun j : Fin Δ ↦ k ≤ j.val)).card = Δ - k := by
        have hlt_set : Finset.univ.filter (fun j : Fin Δ ↦ j.val < k) =
            Finset.univ.image (Fin.castLE hk) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
        have hge_set : Finset.univ.filter (fun j : Fin Δ ↦ k ≤ j.val) =
            Finset.univ \ (Finset.univ.filter (fun j : Fin Δ ↦ j.val < k)) := by
          ext j; simp
        rw [hge_set, Finset.card_sdiff, Finset.inter_univ, hlt_set,
          Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
        simp only [Finset.card_univ, Fintype.card_fin]
      rwa [Fintype.card_subtype]
    have hB : B.card = Δ - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let eB : {j : Fin Δ // k ≤ j.val} ≃ B := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]; exact hBcard)
  let pre' : Fin k → Λ := fun i ↦
    (pre (eA i).1).get ((Finset.mem_filter.mp (eA i).2).2)
  have hpre' : ∀ i : Fin k, pre' i ∈ S := by
    intro i
    have his : (pre (eA i).1).isSome = true := (Finset.mem_filter.mp (eA i).2).2
    exact hpre (eA i).1 (pre' i) (by simp [pre'])
  obtain ⟨c, hc_pre, hc_col, hc_virt⟩ := (isGreedySet_iff hΔ P S).mp hS k hk pre' hpre'
  let portToStar : Fin Δ → Fin Δ := fun p ↦
    if hp : p ∈ A then
      ⟨(eA.symm ⟨p, hp⟩).val, lt_of_lt_of_le (eA.symm ⟨p, hp⟩).isLt hk⟩
    else
      (eB.symm ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩⟩).1
  have hbij_star : Function.Bijective portToStar := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro p₁ p₂ heq
    dsimp only [portToStar] at heq
    by_cases h1 : p₁ ∈ A <;> by_cases h2 : p₂ ∈ A
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hval : eA.symm ⟨p₁, h1⟩ = eA.symm ⟨p₂, h2⟩ :=
        Fin.ext (congrArg (Fin.val : Fin Δ → ℕ) heq)
      exact congrArg Subtype.val (eA.symm.injective hval)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hlt : (eA.symm ⟨p₁, h1⟩).val < k := (eA.symm ⟨p₁, h1⟩).isLt
      have hge : k ≤ (eB.symm ⟨p₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₂, h2⟩⟩).1.val :=
        (eB.symm ⟨p₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₂, h2⟩⟩).2
      have hval := congrArg (Fin.val : Fin Δ → ℕ) heq
      dsimp only at hval
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hlt : (eA.symm ⟨p₂, h2⟩).val < k := (eA.symm ⟨p₂, h2⟩).isLt
      have hge : k ≤ (eB.symm ⟨p₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₁, h1⟩⟩).1.val :=
        (eB.symm ⟨p₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₁, h1⟩⟩).2
      have hval := congrArg (Fin.val : Fin Δ → ℕ) heq
      dsimp only at hval
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hsub : eB.symm ⟨p₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₁, h1⟩⟩ =
          eB.symm ⟨p₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₂, h2⟩⟩ := Subtype.ext heq
      exact congrArg Subtype.val (eB.symm.injective hsub)
  let out : Fin Δ → Λ := fun p ↦
    c ⟨(none, regStarPortEdge none (portToStar p)), regStar_inc_port hΔ k hk none _⟩
  refine ⟨out, ?_, ?_, ?_⟩
  · have hvc : (Finset.univ : Finset (Fin Δ)).val.map out =
        LCL.vertexColors (regStar hΔ k hk) c none := by
      rw [vertexColors_regStar]
      let eStar : Fin Δ ≃ Fin Δ := Equiv.ofBijective portToStar hbij_star
      have hmap : (Finset.univ : Finset (Fin Δ)).val.map portToStar =
          (Finset.univ : Finset (Fin Δ)).val := by
        change (Finset.univ : Finset (Fin Δ)).val.map eStar = (Finset.univ : Finset (Fin Δ)).val
        simp
      calc (Finset.univ : Finset (Fin Δ)).val.map out
          = ((Finset.univ : Finset (Fin Δ)).val.map portToStar).map
              (fun q ↦ c ⟨(none, regStarPortEdge none q), regStar_inc_port hΔ k hk none q⟩) := by
            rw [Multiset.map_map]; rfl
        _ = (Finset.univ : Finset (Fin Δ)).val.map
              (fun q ↦ c ⟨(none, regStarPortEdge none q), regStar_inc_port hΔ k hk none q⟩) := by
            rw [hmap]
    rw [hvc]
    exact ((LCL.isColoring_iff P (regStar hΔ k hk) c).mp hc_col).1 none
  · intro p σ hpσ
    have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp [hpσ]⟩
    set i : Fin k := eA.symm ⟨p, hpA⟩
    have hport : regStarPortEdge (Δ := Δ) (k := k) none (portToStar p) = Sum.inl i := by
      dsimp only [portToStar]
      simp only [hpA, ↓reduceDIte, regStarPortEdge_def]
      split_ifs with h
      · rfl
      · exact absurd i.isLt h
    have hout : out p =
        c ⟨(none, Sum.inl i), (regStar_inc_inl hΔ k hk none i).mpr (Or.inl rfl)⟩ := by
      dsimp only [out]
      congr 1
      exact Subtype.ext (Prod.ext rfl hport)
    have hpre_eq : pre' i = σ := by
      have heAi : (eA i).1 = p := congrArg Subtype.val (eA.apply_symm_apply ⟨p, hpA⟩)
      simp only [pre', heAi, hpσ, Option.get_some]
    have hleaf_inc : (regStar hΔ k hk).inc (some i) (Sum.inl i) :=
      (regStar_inc_inl hΔ k hk (some i) i).mpr (Or.inr rfl)
    have hleaf : c ⟨(some i, Sum.inl i), hleaf_inc⟩ = σ := by
      have hhe : (⟨(some i, Sum.inl i), hleaf_inc⟩ : (regStar hΔ k hk).HalfEdge) =
          regStarLeafHalfEdge hΔ k hk i := Subtype.ext (regStarLeafHalfEdge_val hΔ k hk i).symm
      rw [hhe, hc_pre i, hpre_eq]
    have hedge := ((LCL.isColoring_iff P (regStar hΔ k hk) c).mp hc_col).2
      (Sum.inl i) none (some i)
      ((regStar_inc_inl hΔ k hk none i).mpr (Or.inl rfl)) hleaf_inc (by simp)
    rw [hout, ← hleaf]
    exact hedge
  · intro p hpnone
    have hpA : p ∉ A := by simp [A, hpnone]
    set j : {j : Fin Δ // k ≤ j.val} :=
      eB.symm ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpA⟩⟩
    have hport : regStarPortEdge (Δ := Δ) (k := k) none (portToStar p) =
        Sum.inr (Sum.inl j) := by
      have hnotlt : ¬ j.1.val < k := Nat.not_lt.mpr j.2
      dsimp only [portToStar]
      simp only [hpA, ↓reduceDIte, regStarPortEdge_def]
      split_ifs with h
      · exact absurd h hnotlt
      · rfl
    have hvirt : (regStar hΔ k hk).IsVirtualEdge (regStarPortEdge none (portToStar p)) := by
      rw [hport, regStar_isVirtualEdge_iff]
      exact ⟨Sum.inl j, rfl⟩
    exact hc_virt _ (regStar_inc_port hΔ k hk none (portToStar p)) hvirt

private noncomputable def greedyPortStep {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} {S : Set Λ} (hS : IsGreedySet hΔ P S)
    (pre : Fin Δ → Option Λ) : Fin Δ → Λ := by
  classical
  exact if h : ∀ p σ, pre p = some σ → σ ∈ S then
    Classical.choose (exists_greedy_port_extension hΔ hS pre h)
  else
    fun _ ↦ Classical.choice (nonempty_of_isGreedySet hΔ hS)

private lemma greedyPortStep_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} {S : Set Λ} (hS : IsGreedySet hΔ P S)
    (pre : Fin Δ → Option Λ) (hpre : ∀ p σ, pre p = some σ → σ ∈ S) :
    (Finset.univ : Finset (Fin Δ)).val.map (greedyPortStep hΔ hS pre) ∈ P.V ∧
    (∀ p σ, pre p = some σ → ({greedyPortStep hΔ hS pre p, σ} : Multiset Λ) ∈ P.E) ∧
    (∀ p, pre p = none → greedyPortStep hΔ hS pre p ∈ S) := by
  have heq : greedyPortStep hΔ hS pre =
      Classical.choose (exists_greedy_port_extension hΔ hS pre hpre) := by
    unfold greedyPortStep
    exact dite_eq_left hpre
  rw [heq]
  exact Classical.choose_spec (exists_greedy_port_extension hΔ hS pre hpre)

/-! ### Self-Contained Computability Combinators -/

private lemma comp_nat_find {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) (h : ∀ a, ∃ n, p a n = true) :
    Computable (fun a ↦ Nat.find (h a)) := by
  have hpart : Partrec (fun a ↦ Nat.rfind (fun n ↦ (Part.some (p a n) : Part Bool))) :=
    Partrec.rfind hp.partrec
  have heq : (fun a ↦ (Nat.find (h a) : Part ℕ)) =
      fun a ↦ Nat.rfind (fun n ↦ (Part.some (p a n) : Part Bool)) := by
    funext a
    ext m
    let f : ℕ →. Bool := fun n ↦ Part.some (p a n)
    change m ∈ Part.some (Nat.find (h a)) ↔ m ∈ Nat.rfind f
    rw [Part.mem_some_iff, Nat.mem_rfind]
    simp only [f, Part.mem_some_iff]
    constructor
    · rintro rfl
      refine ⟨(Nat.find_spec (h a)).symm, fun {k} hk ↦ ?_⟩
      exact (Bool.eq_false_iff.mpr (Nat.find_min (h a) hk)).symm
    · rintro ⟨hm, hmin⟩
      exact ((Nat.find_eq_iff (h a)).mpr ⟨hm.symm, fun k hk hkt ↦
        Bool.false_ne_true ((hmin hk).trans hkt)⟩).symm
  exact show Partrec (fun a ↦ (Nat.find (h a) : Part ℕ)) from heq ▸ hpart

private lemma comp_nat_rec' {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × ℕ × σ ↦ h q.1 q.2)) :
    Computable (fun a ↦ Nat.rec (motive := fun _ ↦ σ) (g a) (fun i s ↦ h a (i, s)) (f a)) :=
  Computable.nat_rec hf hg (show Computable₂ h from hh)

private lemma comp_option_casesOn' {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α → σ} {h : α → β → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × β ↦ h q.1 q.2)) :
    Computable (fun a ↦ Option.casesOn (motive := fun _ ↦ σ) (f a) (g a) (h a)) :=
  Computable.option_casesOn hf hg (show Computable₂ h from hh)

private lemma comp_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Bool} {f g : α → σ} (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ if p a then f a else g a) := by
  have h := Computable.cond hp hf hg
  have heq : (fun a ↦ cond (p a) (f a) (g a)) = fun a ↦ if p a then f a else g a := by
    funext a; cases p a <;> rfl
  rwa [heq] at h

private lemma comp_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ f a && g a) := by
  have h := Computable.cond hf hg (Computable.const false)
  have heq : (fun a ↦ cond (f a) (g a) false) = fun a ↦ f a && g a := by
    funext a; cases f a <;> rfl
  rwa [heq] at h

private lemma comp_beq {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable₂ (fun x y : α ↦ decide (x = y)) :=
  (computablePred_iff_computable_decide (p := fun p : α × α ↦ p.1 = p.2)).mp
    (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred

private lemma comp_nat_beq : Computable₂ (fun x y : ℕ ↦ x == y) := by
  have heq : (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) = fun p ↦ p.1 == p.2 := by
    funext ⟨a, b⟩; by_cases h : a = b <;> simp [h]
  exact show Computable (fun p : ℕ × ℕ ↦ p.1 == p.2) from heq ▸ (comp_beq (α := ℕ))

private lemma comp_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × σ × β ↦ h q.1 q.2)) :
    Computable (fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a)) := by
  have hstep : Computable (fun q : α × ℕ × σ ↦
      Option.casesOn (motive := fun _ ↦ σ) ((f q.1)[q.2.1]?) q.2.2 (fun b ↦ h q.1 (q.2.2, b))) :=
    comp_option_casesOn'
      (Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd)))
  have hrec := comp_nat_rec' (Computable.list_length.comp hf) hg
    (h := fun a p ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[p.1]?) p.2 (fun b ↦ h a (p.2, b)))
    hstep
  have heq : (fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a)) =
      fun a ↦ Nat.rec (motive := fun _ ↦ σ) (g a)
        (fun i s ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[i]?) s (fun b ↦ h a (s, b)))
        (f a).length := by
    funext a
    suffices ∀ k ≤ (f a).length,
        ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) =
        Nat.rec (motive := fun _ ↦ σ) (g a)
          (fun i s ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[i]?) s (fun b ↦ h a (s, b))) k by
      simpa using this (f a).length le_rfl
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < (f a).length := Nat.lt_of_succ_le hk
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hk')]
      simp [List.getElem?_eq_getElem hk']
  rwa [heq]

private lemma comp_list_range : Computable List.range := by
  have hrec := comp_nat_rec' (f := id) (g := fun _ ↦ ([] : List ℕ))
    (h := fun _ p ↦ p.2 ++ [p.1]) Computable.id (Computable.const [])
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))
  have heq : List.range = fun n ↦ Nat.rec (motive := fun _ ↦ List ℕ) []
      (fun i acc ↦ acc ++ [i]) n := by
    funext n; induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih]
  rwa [heq]

private lemma comp_list_map' {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a ↦ (f a).map (g a)) := by
  have hfold := comp_list_foldl hf (Computable.const ([] : List σ))
    (h := fun a p ↦ p.1 ++ [g a p.2])
    (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd)))
  have heq : (fun a ↦ (f a).map (g a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ acc ++ [g a b]) [] := by
    funext a
    suffices ∀ (l : List β) (acc : List σ),
        l.foldl (fun s b ↦ s ++ [g a b]) acc = acc ++ l.map (g a) by
      simpa using (this (f a) []).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; simp [ih, List.append_assoc]
  rwa [heq]

private lemma comp_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).filter (p a)) := by
  have hfold := comp_list_foldl hf (Computable.const ([] : List β))
    (h := fun a q ↦ if p a q.2 then q.1 ++ [q.2] else q.1)
    (comp_ite (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd))
  have heq : (fun a ↦ (f a).filter (p a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ if p a b then acc ++ [b] else acc) [] := by
    funext a
    suffices ∀ (l : List β) (acc : List β),
        l.foldl (fun s b ↦ if p a b then s ++ [b] else s) acc = acc ++ l.filter (p a) by
      simpa using (this (f a) []).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      cases hpb : p a b <;> simp [hpb, ih, List.append_assoc]
  rwa [heq]

private lemma comp_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).find? (p a)) := by
  have hfold := comp_list_foldl hf (Computable.const (none : Option β))
    (h := fun a q ↦ Option.casesOn (motive := fun _ ↦ Option β) q.1
      (if p a q.2 then some q.2 else none) some)
    (comp_option_casesOn' (Computable.fst.comp Computable.snd)
      (comp_ite (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.const none))
      (Computable.option_some.comp Computable.snd))
  have heq : (fun a ↦ (f a).find? (p a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ Option.casesOn (motive := fun _ ↦ Option β) acc
        (if p a b then some b else none) some) none := by
    funext a
    suffices ∀ (l : List β) (acc : Option β),
        l.foldl (fun s b ↦ Option.casesOn (motive := fun _ ↦ Option β) s
          (if p a b then some b else none) some) acc =
        match acc with | some x => some x | none => l.find? (p a) by
      simpa using (this (f a) none).symm
    intro l; induction l with
    | nil => intro acc; cases acc <;> rfl
    | cons b l ih =>
      intro acc; cases acc with
      | some x => rw [List.foldl_cons]; exact ih (some x)
      | none =>
        rw [List.foldl_cons, List.find?_cons]
        cases hpb : p a b <;> simpa [hpb] using ih _
  rwa [heq]

private lemma computable_of_finite_support {β : Type*} [Primcodable β]
    (g : ℕ → β) (M : ℕ) (hconst : ∀ x, M ≤ x → g x = g M) : Computable g := by
  induction M generalizing g with
  | zero =>
    have heq : g = fun _ ↦ g 0 := funext fun x ↦ hconst x (Nat.zero_le x)
    rw [heq]
    exact Computable.const (g 0)
  | succ M ih =>
    let g' : ℕ → β := fun x ↦ if M ≤ x then g (M + 1) else g x
    have hg'_const : ∀ x, M ≤ x → g' x = g' M := by
      intro x hx
      simp [g', hx]
    have hg'_comp : Computable g' := ih g' hg'_const
    have heq : g = fun x ↦ if decide (x = M) then g M else g' x := by
      funext x
      by_cases hx : x = M
      · simp [hx]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, g']
        by_cases hle : M ≤ x
        · simp only [hle, ↓reduceIte]
          exact hconst x (by omega)
        · simp [hle]
    rw [heq]
    exact comp_ite (comp_beq.comp Computable.id (Computable.const M))
      (Computable.const (g M)) hg'_comp

private def encodeBase (b : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc x ↦ acc * b + x) 0

private lemma computable_encodeBase (b : ℕ) : Computable (encodeBase b) :=
  comp_list_foldl (α := List ℕ) (β := ℕ) (σ := ℕ) Computable.id (Computable.const 0)
    (h := fun _ q ↦ q.1 * b + q.2)
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp
        (Computable.fst.comp Computable.snd) (Computable.const b))
      (Computable.snd.comp Computable.snd))

private lemma encodeBase_lt {b : ℕ} :
    ∀ (L : List ℕ), (∀ x ∈ L, x < b) → encodeBase b L < b ^ L.length := by
  suffices ∀ (L : List ℕ) (acc : ℕ), (∀ x ∈ L, x < b) →
      L.foldl (fun a x ↦ a * b + x) acc < (acc + 1) * b ^ L.length by
    intro L hL
    simpa [encodeBase] using this L 0 hL
  intro L
  induction L with
  | nil =>
    intro acc _
    simp
  | cons x L ih =>
    intro acc hmem
    simp only [List.foldl_cons, List.length_cons]
    have hx : x < b := hmem x (by simp)
    have hL : ∀ y ∈ L, y < b := fun y hy ↦ hmem y (by simp [hy])
    have hlt := ih (acc * b + x) hL
    have hle : acc * b + x + 1 ≤ (acc + 1) * b := by
      have : (acc + 1) * b = acc * b + b := by ring
      omega
    calc L.foldl (fun a y ↦ a * b + y) (acc * b + x)
        < (acc * b + x + 1) * b ^ L.length := hlt
      _ ≤ (acc + 1) * b * b ^ L.length := Nat.mul_le_mul_right _ hle
      _ = (acc + 1) * b ^ (L.length + 1) := by rw [pow_succ']; ring

private lemma encodeBase_injective {b : ℕ} (hb : 0 < b) :
    ∀ (L₁ L₂ : List ℕ), L₁.length = L₂.length →
      (∀ x ∈ L₁, x < b) → (∀ x ∈ L₂, x < b) →
      encodeBase b L₁ = encodeBase b L₂ → L₁ = L₂ := by
  have haux : ∀ (L : List ℕ) (acc : ℕ),
      L.foldl (fun a x ↦ a * b + x) acc = acc * b ^ L.length + encodeBase b L := by
    intro L
    induction L with
    | nil => intro acc; simp [encodeBase]
    | cons x L ih =>
      intro acc
      simp only [encodeBase, List.foldl_cons, List.length_cons]
      rw [ih (acc * b + x), ih (0 * b + x)]
      simp only [zero_mul, zero_add]
      rw [pow_succ']
      ring
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ hlen _ _ _
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x₁ L₁ ih =>
    intro L₂ hlen h1 h2 heq
    cases L₂ with
    | nil => simp at hlen
    | cons x₂ L₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx₁ : x₁ < b := h1 x₁ (by simp)
      have hx₂ : x₂ < b := h2 x₂ (by simp)
      have hL₁ : ∀ y ∈ L₁, y < b := fun y hy ↦ h1 y (by simp [hy])
      have hL₂ : ∀ y ∈ L₂, y < b := fun y hy ↦ h2 y (by simp [hy])
      have hlt₁ : encodeBase b L₁ < b ^ L₁.length := encodeBase_lt L₁ hL₁
      have hlt₂ : encodeBase b L₂ < b ^ L₂.length := encodeBase_lt L₂ hL₂
      have he₁ : encodeBase b (x₁ :: L₁) = x₁ * b ^ L₁.length + encodeBase b L₁ := by
        simp only [encodeBase, List.foldl_cons, zero_mul, zero_add]
        exact haux L₁ x₁
      have he₂ : encodeBase b (x₂ :: L₂) = x₂ * b ^ L₂.length + encodeBase b L₂ := by
        simp only [encodeBase, List.foldl_cons, zero_mul, zero_add]
        exact haux L₂ x₂
      rw [he₁, he₂, hlen] at heq
      have hpos : 0 < b ^ L₂.length := pow_pos hb _
      have hx : x₁ = x₂ := by
        have hq₁ : (x₁ * b ^ L₂.length + encodeBase b L₁) / b ^ L₂.length = x₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
            Nat.div_eq_of_lt (hlen ▸ hlt₁), zero_add]
        have hq₂ : (x₂ * b ^ L₂.length + encodeBase b L₂) / b ^ L₂.length = x₂ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
            Nat.div_eq_of_lt hlt₂, zero_add]
        rw [← hq₁, heq, hq₂]
      subst hx
      have hrem : encodeBase b L₁ = encodeBase b L₂ := by omega
      exact congrArg (x₁ :: ·) (ih L₂ hlen hL₁ hL₂ hrem)

private lemma list_getElem?_eq_some_iff_mem_range_find {L : List ℕ} {e : ℕ}
    (_hnd : L.Nodup) (he : e ∈ L) :
    ∃ j : ℕ, j < L.length ∧
      (List.range L.length).find? (fun i ↦ L[i]? == some e) = some j ∧
      L[j]? = some e := by
  have hex : ∃ i ∈ List.range L.length, (L[i]? == some e) = true := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨j, List.mem_range.mpr hj, by simp [List.getElem?_eq_getElem hj]⟩
  obtain ⟨j, hj_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hj_mem := List.mem_of_find?_eq_some hj_find
  have hj_lt : j < L.length := List.mem_range.mp hj_mem
  have hj_pred : (L[j]? == some e) = true :=
    List.find?_some (p := fun i ↦ L[i]? == some e) hj_find
  exact ⟨j, hj_lt, hj_find, beq_iff_eq.mp hj_pred⟩

private lemma computable_list_getElem?_eq_some_nat :
    Computable (fun q : (List ℕ × ℕ) × ℕ ↦ (q.1.1[q.1.2]? == some q.2)) := by
  have h := comp_option_casesOn'
    (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))
    (Computable.const false)
    (h := fun q x ↦ x == q.2)
    (comp_nat_beq.comp Computable.snd (Computable.snd.comp Computable.fst))
  have heq : (fun q : (List ℕ × ℕ) × ℕ ↦
      Option.casesOn (motive := fun _ ↦ Bool) (q.1.1[q.1.2]?) false (fun x ↦ x == q.2)) =
      fun q ↦ (q.1.1[q.1.2]? == some q.2) := by
    funext ⟨⟨l, i⟩, e⟩
    cases l[i]? <;> rfl
  rwa [heq] at h

private lemma computable_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {d : α → β} (hf : Computable f) (hd : Computable d) :
    Computable (fun a ↦ (f a).getD (d a)) := by
  have h := comp_option_casesOn' hf hd (h := fun _ b ↦ b) Computable.snd
  have heq : (fun a ↦ Option.casesOn (motive := fun _ ↦ β) (f a) (d a) (fun b ↦ b)) =
      fun a ↦ (f a).getD (d a) := by
    funext a; cases f a <;> rfl
  rwa [heq] at h

/-! ### Incident Edge Enumeration for Computable `Δ`-Regular Graphs -/

private noncomputable def graphIncBool {Δ : ℕ} (G : ComputableRegGraph Δ) (x e : ℕ) : Bool := by
  classical
  exact decide (∃ (hx : x ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨x, hx⟩ ⟨e, he⟩)

private lemma graphIncBool_eq_true {Δ : ℕ} (G : ComputableRegGraph Δ) {x e : ℕ} :
    graphIncBool G x e = true ↔
      ∃ (hx : x ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨x, hx⟩ ⟨e, he⟩ := by
  classical simp [graphIncBool]

private lemma computable_graphIncBool {Δ : ℕ} (G : ComputableRegGraph Δ) :
    Computable₂ (graphIncBool G) := by
  classical
  exact (computablePred_iff_computable_decide (p := fun p : ℕ × ℕ ↦
    ∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E), G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩)).mp G.inc_computable

private noncomputable def graphMemVBool {Δ : ℕ} (G : ComputableRegGraph Δ) (x : ℕ) : Bool := by
  classical exact decide (x ∈ G.V)

private lemma graphMemVBool_eq_true {Δ : ℕ} (G : ComputableRegGraph Δ) {x : ℕ} :
    graphMemVBool G x = true ↔ x ∈ G.V := by
  classical simp [graphMemVBool]

private lemma computable_graphMemVBool {Δ : ℕ} (G : ComputableRegGraph Δ) :
    Computable (graphMemVBool G) := by
  classical
  exact (computablePred_iff_computable_decide (p := (· ∈ G.V))).mp G.V_computable

private lemma exists_bound_graphIncList {Δ : ℕ} (G : ComputableRegGraph Δ) (x : ℕ) :
    ∃ M : ℕ,
      (if graphMemVBool G x then ((List.range M).filter (graphIncBool G x)).length == Δ
        else true) = true := by
  by_cases hx : x ∈ G.V
  · have hmem : graphMemVBool G x = true := (graphMemVBool_eq_true G).mpr hx
    let S : Finset ℕ := (G.graph.incidentEdges ⟨x, hx⟩).image Subtype.val
    let M : ℕ := S.sup id + 1
    refine ⟨M, ?_⟩
    simp only [hmem, ↓reduceIte, beq_iff_eq]
    have hnd : ((List.range M).filter (graphIncBool G x)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hset : ((List.range M).filter (graphIncBool G x)).toFinset = S := by
      ext e
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, graphIncBool_eq_true, S,
        Finset.mem_image, RegGraph.mem_incidentEdges, Subtype.exists]
      constructor
      · rintro ⟨_, _, he, hinc⟩; exact ⟨e, he, hinc, rfl⟩
      · rintro ⟨e', he', hinc, rfl⟩
        refine ⟨?_, hx, he', hinc⟩
        have hle : e' ≤ S.sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨e', he'⟩,
            (G.graph.mem_incidentEdges).mpr hinc, rfl⟩)
        omega
    rw [← List.toFinset_card_of_nodup hnd, hset,
      Finset.card_image_of_injective _ Subtype.val_injective,
      G.graph.card_incidentEdges ⟨x, hx⟩]
  · refine ⟨0, ?_⟩
    have hf : graphMemVBool G x = false :=
      Bool.eq_false_iff.mpr (by simpa [graphMemVBool_eq_true] using hx)
    simp [hf]

private noncomputable def graphIncList {Δ : ℕ} (G : ComputableRegGraph Δ) (x : ℕ) : List ℕ :=
  if graphMemVBool G x then
    (List.range (Nat.find (exists_bound_graphIncList G x))).filter (graphIncBool G x)
  else []

private lemma nodup_graphIncList {Δ : ℕ} (G : ComputableRegGraph Δ) (x : ℕ) :
    (graphIncList G x).Nodup := by
  unfold graphIncList
  split_ifs
  · exact List.Nodup.filter _ List.nodup_range
  · exact List.nodup_nil

private lemma mem_graphIncList {Δ : ℕ} (G : ComputableRegGraph Δ) {x e : ℕ} :
    e ∈ graphIncList G x ↔
      ∃ (hx : x ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨x, hx⟩ ⟨e, he⟩ := by
  by_cases hx : x ∈ G.V
  · have hmem : graphMemVBool G x = true := (graphMemVBool_eq_true G).mpr hx
    set M := Nat.find (exists_bound_graphIncList G x)
    have hspec : ((List.range M).filter (graphIncBool G x)).length = Δ := by
      have hs := Nat.find_spec (exists_bound_graphIncList G x)
      change (if graphMemVBool G x then ((List.range M).filter (graphIncBool G x)).length == Δ
        else true) = true at hs
      simpa [hmem] using hs
    have hL : graphIncList G x = (List.range M).filter (graphIncBool G x) := by
      simp only [graphIncList, hmem, ↓reduceIte, M]
    rw [hL]
    let S : Finset ℕ := (G.graph.incidentEdges ⟨x, hx⟩).image Subtype.val
    have hsub : ((List.range M).filter (graphIncBool G x)).toFinset ⊆ S := by
      intro e' he'
      simp only [List.mem_toFinset, List.mem_filter, graphIncBool_eq_true] at he'
      obtain ⟨_, _, he'', hinc⟩ := he'
      exact Finset.mem_image.mpr ⟨⟨e', he''⟩, (G.graph.mem_incidentEdges).mpr hinc, rfl⟩
    have hcard : S.card ≤ ((List.range M).filter (graphIncBool G x)).toFinset.card := by
      rw [List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hspec,
        Finset.card_image_of_injective _ Subtype.val_injective,
        G.graph.card_incidentEdges ⟨x, hx⟩]
    rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
    simp only [S, Finset.mem_image, RegGraph.mem_incidentEdges, Subtype.exists]
    exact ⟨fun ⟨_, he', hinc, heq'⟩ ↦ ⟨hx, heq' ▸ he', heq' ▸ hinc⟩,
      fun ⟨_, he', hinc⟩ ↦ ⟨e, he', hinc, rfl⟩⟩
  · have hf : graphMemVBool G x = false :=
      Bool.eq_false_iff.mpr (by simpa [graphMemVBool_eq_true] using hx)
    simp [graphIncList, hf, hx]

private lemma computable_graphIncList {Δ : ℕ} (G : ComputableRegGraph Δ) :
    Computable (graphIncList G) := by
  have hpred : Computable₂ (fun x M : ℕ ↦
      if graphMemVBool G x then ((List.range M).filter (graphIncBool G x)).length == Δ
      else true) :=
    comp_ite ((computable_graphMemVBool G).comp Computable.fst)
      (comp_nat_beq.comp
        (Computable.list_length.comp
          (comp_list_filter (comp_list_range.comp Computable.snd)
            ((computable_graphIncBool G).comp (Computable.fst.comp Computable.fst) Computable.snd)))
        (Computable.const Δ))
      (Computable.const true)
  have hfind : Computable (fun x ↦ Nat.find (exists_bound_graphIncList G x)) :=
    comp_nat_find hpred (exists_bound_graphIncList G)
  exact comp_ite (computable_graphMemVBool G)
    (comp_list_filter (comp_list_range.comp hfind) (computable_graphIncBool G))
    (Computable.const [])

/-! ### Proposition `prop:greedytocomp`: Greedy LCLs on Computable `Δ`-Regular Graphs -/

/-- Proposition `prop:greedytocomp`: Every greedy LCL on `Δ`-regular graphs admits a computable
`P`-coloring on every computable `Δ`-regular graph (without assuming acyclicity). -/
theorem exists_computable_coloring_of_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ]
    {P : LCL Δ Λ} (hgreedy : IsGreedy hΔ P) (G : ComputableRegGraph Δ) :
    ∃ c : G.graph.HalfEdge → Λ, IsComputableColoring G c ∧ P.IsColoring G.graph c := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  obtain ⟨S, hS⟩ := (isGreedy_iff hΔ P).mp hgreedy
  have hΛ : Nonempty Λ := nonempty_of_isGreedySet hΔ hS
  let n : ℕ := Fintype.card Λ
  have hn : 0 < n := Fintype.card_pos_iff.mpr hΛ
  let eΛ : Λ ≃ Fin n := Fintype.equivFin Λ
  let encPre : (Fin Δ → Option Λ) → ℕ := fun pre ↦
    encodeBase (n + 1) (List.ofFn fun p : Fin Δ ↦
      match pre p with
      | none => 0
      | some σ => (eΛ σ).val + 1)
  have hencPre_lt : ∀ pre : Fin Δ → Option Λ, encPre pre < (n + 1) ^ Δ := by
    intro pre
    have hlt := encodeBase_lt (b := n + 1)
      (List.ofFn fun p : Fin Δ ↦ match pre p with | none => 0 | some σ => (eΛ σ).val + 1)
      (by
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨p, rfl⟩ := hx
        cases pre p with
        | none => simp
        | some σ => exact Nat.succ_lt_succ (eΛ σ).isLt)
    simpa [encPre] using hlt
  have hencPre_inj : Function.Injective encPre := by
    intro pre₁ pre₂ heq
    have hlist := encodeBase_injective (Nat.succ_pos n) _ _ (by simp)
      (by
        intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨p, rfl⟩ := hx
        cases pre₁ p with | none => simp | some σ => exact Nat.succ_lt_succ (eΛ σ).isLt)
      (by
        intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨p, rfl⟩ := hx
        cases pre₂ p with | none => simp | some σ => exact Nat.succ_lt_succ (eΛ σ).isLt)
      heq
    funext p
    have hp := congrArg (fun L : List ℕ ↦ L[p.val]?) hlist
    simp only [List.getElem?_ofFn, p.isLt, ↓reduceDIte, Option.some.injEq] at hp
    cases h1 : pre₁ p <;> cases h2 : pre₂ p <;> simp only [h1, h2] at hp
    · rfl
    · omega
    · omega
    · exact congrArg some (eΛ.injective (Fin.ext (by omega)))
  let table : ℕ → List ℕ := fun code ↦
    if h : ∃ pre : Fin Δ → Option Λ, encPre pre = code then
      List.ofFn fun p : Fin Δ ↦ (eΛ (greedyPortStep hΔ hS (Classical.choose h) p)).val
    else []
  have htable_eq : ∀ pre : Fin Δ → Option Λ,
      table (encPre pre) =
        List.ofFn fun p : Fin Δ ↦ (eΛ (greedyPortStep hΔ hS pre p)).val := by
    intro pre
    have hex : ∃ pre' : Fin Δ → Option Λ, encPre pre' = encPre pre := ⟨pre, rfl⟩
    simp only [table, hex, ↓reduceDIte]
    have hch : Classical.choose hex = pre := hencPre_inj (Classical.choose_spec hex)
    rw [hch]
  have htable_comp : Computable table := by
    refine computable_of_finite_support table ((n + 1) ^ Δ) ?_
    intro x hx
    have hno : ¬ ∃ pre : Fin Δ → Option Λ, encPre pre = x := by
      rintro ⟨pre, rfl⟩
      exact absurd (hencPre_lt pre) (not_lt.mpr hx)
    have hnoM : ¬ ∃ pre : Fin Δ → Option Λ, encPre pre = (n + 1) ^ Δ := by
      rintro ⟨pre, h⟩
      exact absurd (hencPre_lt pre) (by omega)
    simp [table, hno, hnoM]
  let computePreEntry : ℕ → List (List ℕ) → ℕ → ℕ := fun m hist e ↦
    Option.casesOn (motive := fun _ ↦ ℕ) ((List.range m).find? (fun y ↦ graphIncBool G y e))
      0
      (fun y ↦
        Option.casesOn (motive := fun _ ↦ ℕ)
          ((List.range Δ).find? (fun j ↦ (graphIncList G y)[j]? == some e))
          0
          (fun j ↦ (((hist[y]?).getD [])[j]?).getD 0 + 1))
  have hcompPreEntry : Computable (fun q : (ℕ × List (List ℕ)) × ℕ ↦
      computePreEntry q.1.1 q.1.2 q.2) := by
    have hfindY : Computable (fun q : (ℕ × List (List ℕ)) × ℕ ↦
        (List.range q.1.1).find? (fun y ↦ graphIncBool G y q.2)) :=
      comp_list_find?
        (comp_list_range.comp (Computable.fst.comp Computable.fst))
        ((computable_graphIncBool G).comp Computable.snd (Computable.snd.comp Computable.fst))
    have hfindJ : Computable (fun r : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦
        (List.range Δ).find? (fun j ↦ (graphIncList G r.2)[j]? == some r.1.2)) :=
      comp_list_find? (Computable.const (List.range Δ))
        (computable_list_getElem?_eq_some_nat.comp
          (Computable.pair
            (Computable.pair
              ((computable_graphIncList G).comp (Computable.snd.comp Computable.fst))
              Computable.snd)
            (Computable.snd.comp (Computable.fst.comp Computable.fst))))
    have hvalJ : Computable (fun s : (((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ ↦
        (((s.1.1.1.2[s.1.2]?).getD [])[s.2]?).getD 0 + 1) :=
      Computable.succ.comp
        (computable_option_getD
          (Computable.list_getElem?.comp
            (computable_option_getD
              (Computable.list_getElem?.comp
                (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
                (Computable.snd.comp Computable.fst))
              (Computable.const []))
            Computable.snd)
          (Computable.const 0))
    have hbranch : Computable (fun r : ((ℕ × List (List ℕ)) × ℕ) × ℕ ↦
        Option.casesOn (motive := fun _ ↦ ℕ)
          ((List.range Δ).find? (fun j ↦ (graphIncList G r.2)[j]? == some r.1.2))
          0
          (fun j ↦ (((r.1.1.2[r.2]?).getD [])[j]?).getD 0 + 1)) :=
      comp_option_casesOn' hfindJ (Computable.const 0) hvalJ
    exact comp_option_casesOn' hfindY (Computable.const 0) hbranch
  let computeRow : ℕ → List (List ℕ) → List ℕ := fun m hist ↦
    if graphMemVBool G m then
      table (encodeBase (n + 1) ((graphIncList G m).map (computePreEntry m hist)))
    else []
  have hcompRow : Computable (fun q : ℕ × List (List ℕ) ↦ computeRow q.1 q.2) :=
    comp_ite ((computable_graphMemVBool G).comp Computable.fst)
      (htable_comp.comp ((computable_encodeBase (n + 1)).comp
        (comp_list_map' ((computable_graphIncList G).comp Computable.fst) hcompPreEntry)))
      (Computable.const [])
  let stageHist : ℕ → List (List ℕ) := fun m ↦
    Nat.rec (motive := fun _ ↦ List (List ℕ)) [] (fun i hist ↦ hist ++ [computeRow i hist]) m
  have hcompStageHist : Computable stageHist :=
    comp_nat_rec' Computable.id (Computable.const [])
      (h := fun _ q ↦ q.2 ++ [computeRow q.1 q.2])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hcompRow.comp Computable.snd))
  have hstageHist_len : ∀ m, (stageHist m).length = m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [stageHist, ih]
  have hstageHist_prefix : ∀ {m₁ m₂ v : ℕ}, v < m₁ → m₁ ≤ m₂ →
      (stageHist m₂)[v]? = (stageHist m₁)[v]? := by
    intro m₁ m₂ v hv hle
    induction hle with
    | refl => rfl
    | @step k hmk ih =>
      have hv' : v < (stageHist k).length := by rw [hstageHist_len]; exact lt_of_lt_of_le hv hmk
      change (stageHist k ++ [computeRow k (stageHist k)])[v]? = (stageHist m₁)[v]?
      rw [List.getElem?_append_left hv', ih]
  have hstageHist_last : ∀ m, (stageHist (m + 1))[m]? = some (computeRow m (stageHist m)) := by
    intro m
    change (stageHist m ++ [computeRow m (stageHist m)])[m]? = some (computeRow m (stageHist m))
    rw [List.getElem?_append_right (by rw [hstageHist_len])]
    simp [hstageHist_len]
  have hincList_len : ∀ {v : ℕ}, v ∈ G.V → (graphIncList G v).length = Δ := by
    intro v hv
    have hnd := nodup_graphIncList G v
    have hset : (graphIncList G v).toFinset =
        (G.graph.incidentEdges ⟨v, hv⟩).image Subtype.val := by
      ext e
      simp only [List.mem_toFinset, mem_graphIncList, Finset.mem_image, RegGraph.mem_incidentEdges,
        Subtype.exists]
      exact ⟨fun ⟨_, he, hinc⟩ ↦ ⟨e, he, hinc, rfl⟩,
        fun ⟨_, he, hinc, heq⟩ ↦ ⟨hv, heq ▸ he, heq ▸ hinc⟩⟩
    rw [← List.toFinset_card_of_nodup hnd, hset,
      Finset.card_image_of_injective _ Subtype.val_injective,
      G.graph.card_incidentEdges ⟨v, hv⟩]
  let rowAt (v : ℕ) : List ℕ := ((stageHist (v + 1))[v]?).getD []
  have hinv : ∀ m : ℕ, ∀ v < m, ∀ (hv : v ∈ G.V),
      (rowAt v).length = Δ ∧
      (∀ j : Fin Δ, ((rowAt v)[j.val]?).getD 0 < n) ∧
      (∀ (col : Fin Δ → Λ),
        (∀ j : Fin Δ, (eΛ (col j)).val = ((rowAt v)[j.val]?).getD 0) →
        ((Finset.univ : Finset (Fin Δ)).val.map col ∈ P.V) ∧
        (∀ (j : Fin Δ) (y : ℕ) (hy : y < v) (e : ℕ),
          (graphIncList G v)[j.val]? = some e → graphIncBool G y e = true →
          ∀ (j' : Fin Δ), (graphIncList G y)[j'.val]? = some e →
            ∀ (σy : Λ), (eΛ σy).val = ((rowAt y)[j'.val]?).getD 0 →
            ({col j, σy} : Multiset Λ) ∈ P.E) ∧
        (∀ (j : Fin Δ) (e : ℕ), (graphIncList G v)[j.val]? = some e →
          (∀ y < v, graphIncBool G y e = false) → col j ∈ S)) := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv hmV
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | hveq
      · exact ih v hlt hmV
      · subst v
        have hrowAt : rowAt m = computeRow m (stageHist m) := by
          simp [rowAt, hstageHist_last]
        have hmemV : graphMemVBool G m = true := (graphMemVBool_eq_true G).mpr hmV
        have hincLen : (graphIncList G m).length = Δ := hincList_len hmV
        let pre : Fin Δ → Option Λ := fun p ↦
          let e := (graphIncList G m)[p.val]'(by omega)
          match (List.range m).find? (fun y ↦ graphIncBool G y e) with
          | none => none
          | some y =>
            let j' := ((List.range Δ).find? (fun j ↦ (graphIncList G y)[j]? == some e)).getD 0
            let val := ((rowAt y)[j']?).getD 0
            if hlt : val < n then some (eΛ.symm ⟨val, hlt⟩) else none
        have hpre_map : (graphIncList G m).map (computePreEntry m (stageHist m)) =
            List.ofFn fun p : Fin Δ ↦
              match pre p with
              | none => 0
              | some σ => (eΛ σ).val + 1 := by
          apply List.ext_getElem (by simp [hincLen])
          intro i hi₁ hi₂
          have hi_len : i < (graphIncList G m).length := by simpa [List.length_map] using hi₁
          simp only [List.getElem_map, List.getElem_ofFn]
          set e := (graphIncList G m)[i]'hi_len
          have he_mem : e ∈ graphIncList G m := List.getElem_mem hi_len
          obtain ⟨_, heE, hinc_m⟩ := (mem_graphIncList G).mp he_mem
          dsimp only [computePreEntry, pre]
          have he_eq : (graphIncList G m)[i]'(by omega) = e := rfl
          simp only [he_eq]
          cases hfy : (List.range m).find? (fun y ↦ graphIncBool G y e) with
          | none => rfl
          | some y =>
            have hy_lt : y < m := List.mem_range.mp (List.mem_of_find?_eq_some hfy)
            have hy_inc : graphIncBool G y e = true :=
              List.find?_some (p := fun y ↦ graphIncBool G y e) hfy
            obtain ⟨hyV, _, hinc_y⟩ := (graphIncBool_eq_true G).mp hy_inc
            have he_mem_y : e ∈ graphIncList G y := (mem_graphIncList G).mpr ⟨hyV, heE, hinc_y⟩
            have hyLen : (graphIncList G y).length = Δ := hincList_len hyV
            obtain ⟨j', hj'_lt, hj'_find, _⟩ :=
              list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G y) he_mem_y
            rw [hyLen] at hj'_lt hj'_find
            have hhist_eq : (stageHist m)[y]? = (stageHist (y + 1))[y]? :=
              hstageHist_prefix (Nat.lt_succ_self y) (Nat.succ_le_of_lt hy_lt)
            have hlt_n : ((rowAt y)[j']?).getD 0 < n := (ih y hy_lt hyV).2.1 ⟨j', hj'_lt⟩
            simp only [hj'_find, Option.getD_some, hhist_eq, rowAt, hlt_n, ↓reduceDIte,
              Equiv.apply_symm_apply]
        have hpre_S : ∀ p σ, pre p = some σ → σ ∈ S := by
          intro p σ hpσ
          set e := (graphIncList G m)[p.val]'(by omega)
          have he_mem : e ∈ graphIncList G m := List.getElem_mem (by omega)
          obtain ⟨_, heE, hinc_m⟩ := (mem_graphIncList G).mp he_mem
          dsimp only [pre] at hpσ
          change (match (List.range m).find? (fun y ↦ graphIncBool G y e) with
            | none => none
            | some y =>
              let j' := ((List.range Δ).find? (fun j ↦ (graphIncList G y)[j]? == some e)).getD 0
              let val := ((rowAt y)[j']?).getD 0
              if hlt : val < n then some (eΛ.symm ⟨val, hlt⟩) else none) = some σ at hpσ
          cases hfy : (List.range m).find? (fun y ↦ graphIncBool G y e) with
          | none => simp [hfy] at hpσ
          | some y =>
            simp only [hfy] at hpσ
            have hy_lt : y < m := List.mem_range.mp (List.mem_of_find?_eq_some hfy)
            have hy_inc : graphIncBool G y e = true :=
              List.find?_some (p := fun y ↦ graphIncBool G y e) hfy
            obtain ⟨hyV, _, hinc_y⟩ := (graphIncBool_eq_true G).mp hy_inc
            have he_mem_y : e ∈ graphIncList G y := (mem_graphIncList G).mpr ⟨hyV, heE, hinc_y⟩
            have hyLen : (graphIncList G y).length = Δ := hincList_len hyV
            obtain ⟨j', hj'_lt, hj'_find, hj'_get⟩ :=
              list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G y) he_mem_y
            rw [hyLen] at hj'_lt hj'_find
            have hlt_n : ((rowAt y)[j']?).getD 0 < n := (ih y hy_lt hyV).2.1 ⟨j', hj'_lt⟩
            simp only [hj'_find, Option.getD_some, hlt_n, ↓reduceDIte, Option.some.injEq] at hpσ
            have hno_z : ∀ z < y, graphIncBool G z e = false := by
              intro z hz
              rw [Bool.eq_false_iff]
              intro hzt
              obtain ⟨hzV, _, hinc_z⟩ := (graphIncBool_eq_true G).mp hzt
              have hne : (⟨y, hyV⟩ : {x : ℕ // x ∈ G.V}) ≠ ⟨m, hmV⟩ := fun h ↦ by
                have := congrArg Subtype.val h; dsimp at this; omega
              rcases G.graph.eq_or_eq_of_inc_of_ne hne hinc_y hinc_m hinc_z with hzy | hzm
              · have := congrArg Subtype.val hzy; dsimp at this; omega
              · have := congrArg Subtype.val hzm; dsimp at this; omega
            let colY : Fin Δ → Λ := fun j ↦
              eΛ.symm ⟨((rowAt y)[j.val]?).getD 0, (ih y hy_lt hyV).2.1 j⟩
            have hcolY_eq : ∀ j : Fin Δ, (eΛ (colY j)).val = ((rowAt y)[j.val]?).getD 0 := by
              intro j; simp [colY]
            have hmemS := ((ih y hy_lt hyV).2.2 colY hcolY_eq).2.2 ⟨j', hj'_lt⟩ e hj'_get hno_z
            rwa [← hpσ]
        have hrow_eq : rowAt m =
            List.ofFn fun p : Fin Δ ↦ (eΛ (greedyPortStep hΔ hS pre p)).val := by
          rw [hrowAt]
          simp only [computeRow, hmemV, ↓reduceIte, hpre_map]
          exact htable_eq pre
        have hspec := greedyPortStep_spec hΔ hS pre hpre_S
        refine ⟨by rw [hrow_eq, List.length_ofFn], ?_, ?_⟩
        · intro j
          rw [hrow_eq, List.getElem?_ofFn]
          simp only [j.isLt, ↓reduceDIte, Option.getD_some]
          exact (eΛ _).isLt
        · intro col hcol
          have hcol_eq : col = greedyPortStep hΔ hS pre := by
            funext j
            apply eΛ.injective
            apply Fin.ext
            rw [hcol j, hrow_eq, List.getElem?_ofFn]
            simp [j.isLt]
          subst hcol_eq
          refine ⟨hspec.1, ?_, ?_⟩
          · intro j y hy e hej hy_inc j' hj' σy hσy
            have he_val : (graphIncList G m)[j.val]'(by omega) = e := by
              rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hej
              exact hej
            have hex : ∃ y' ∈ List.range m, graphIncBool G y' e = true :=
              ⟨y, List.mem_range.mpr hy, hy_inc⟩
            obtain ⟨y₀, hy₀_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
            have hy₀_lt : y₀ < m := List.mem_range.mp (List.mem_of_find?_eq_some hy₀_find)
            have hy₀_inc : graphIncBool G y₀ e = true :=
              List.find?_some (p := fun x ↦ graphIncBool G x e) hy₀_find
            obtain ⟨hyV, heE, hinc_y⟩ := (graphIncBool_eq_true G).mp hy_inc
            obtain ⟨hy₀V, _, hinc_y₀⟩ := (graphIncBool_eq_true G).mp hy₀_inc
            have he_mem_m : e ∈ graphIncList G m := he_val ▸ List.getElem_mem (by omega)
            obtain ⟨_, _, hinc_m⟩ := (mem_graphIncList G).mp he_mem_m
            have hy₀_eq : y₀ = y := by
              have hne : (⟨y, hyV⟩ : {x : ℕ // x ∈ G.V}) ≠ ⟨m, hmV⟩ := fun h ↦ by
                have := congrArg Subtype.val h; dsimp at this; omega
              rcases G.graph.eq_or_eq_of_inc_of_ne hne hinc_y hinc_m hinc_y₀ with h1 | h2
              · exact congrArg Subtype.val h1
              · have := congrArg Subtype.val h2; dsimp at this; omega
            subst y₀
            have he_mem_y : e ∈ graphIncList G y := (mem_graphIncList G).mpr ⟨hyV, heE, hinc_y⟩
            have hyLen : (graphIncList G y).length = Δ := hincList_len hyV
            obtain ⟨j₀, hj₀_lt, hj₀_find, hj₀_get⟩ :=
              list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G y) he_mem_y
            rw [hyLen] at hj₀_lt hj₀_find
            have hj₀_eq : j₀ = j'.val := by
              rw [List.getElem?_eq_getElem (by omega)] at hj₀_get hj'
              have h1 := Option.some.inj hj₀_get
              have h2 := Option.some.inj hj'
              exact (List.Nodup.getElem_inj_iff (nodup_graphIncList G y)).mp (h1.trans h2.symm)
            have hpre_j : pre j = some σy := by
              dsimp only [pre]
              simp only [he_val, hy₀_find, hj₀_find, Option.getD_some, hj₀_eq]
              have hlt_n : ((rowAt y)[j'.val]?).getD 0 < n := (ih y hy hyV).2.1 j'
              simp only [hlt_n, ↓reduceDIte, Option.some.injEq]
              exact eΛ.injective (by simp [Fin.ext_iff, hσy])
            exact hspec.2.1 j σy hpre_j
          · intro j e hej hno
            have he_val : (graphIncList G m)[j.val]'(by omega) = e := by
              rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hej
              exact hej
            have hfind_none : (List.range m).find? (fun y ↦ graphIncBool G y e) = none := by
              rw [List.find?_eq_none]
              intro y hy
              rw [List.mem_range] at hy
              simp [hno y hy]
            have hpre_j : pre j = none := by
              dsimp only [pre]
              simp [he_val, hfind_none]
            exact hspec.2.2 j hpre_j
  let colorNat : ℕ → ℕ → ℕ := fun v e ↦
    Option.casesOn (motive := fun _ ↦ ℕ)
      ((List.range Δ).find? (fun j ↦ (graphIncList G v)[j]? == some e))
      0
      (fun j ↦ (((stageHist (v + 1))[v]?).getD [])[j]?.getD 0)
  have hcompColorNat : Computable₂ colorNat := by
    have hp : Computable₂ (fun (a : ℕ × ℕ) (j : ℕ) ↦ (graphIncList G a.1)[j]? == some a.2) :=
      computable_list_getElem?_eq_some_nat.comp
        (Computable.pair
          (Computable.pair
            ((computable_graphIncList G).comp (Computable.fst.comp Computable.fst))
            Computable.snd)
          (Computable.snd.comp Computable.fst))
    have hfind : Computable (fun a : ℕ × ℕ ↦
        (List.range Δ).find? (fun j ↦ (graphIncList G a.1)[j]? == some a.2)) :=
      comp_list_find? (Computable.const (List.range Δ)) hp
    have hrow : Computable (fun q : (ℕ × ℕ) × ℕ ↦ ((stageHist (q.1.1 + 1))[q.1.1]?).getD []) :=
      computable_option_getD
        (Computable.list_getElem?.comp
          (hcompStageHist.comp (Computable.succ.comp (Computable.fst.comp Computable.fst)))
          (Computable.fst.comp Computable.fst))
        (Computable.const [])
    have hsome : Computable (fun q : (ℕ × ℕ) × ℕ ↦
        (((stageHist (q.1.1 + 1))[q.1.1]?).getD [])[q.2]?.getD 0) :=
      computable_option_getD
        (Computable.list_getElem?.comp hrow Computable.snd)
        (Computable.const 0)
    exact comp_option_casesOn' hfind (Computable.const 0) hsome
  have hcolorNat_lt : ∀ {v e : ℕ} (hv : v ∈ G.V) (he : e ∈ G.E),
      G.graph.inc ⟨v, hv⟩ ⟨e, he⟩ → colorNat v e < n := by
    intro v e hv he hinc
    have he_mem : e ∈ graphIncList G v := (mem_graphIncList G).mpr ⟨hv, he, hinc⟩
    have hvLen : (graphIncList G v).length = Δ := hincList_len hv
    obtain ⟨j, hj_lt, hj_find, _⟩ :=
      list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G v) he_mem
    rw [hvLen] at hj_lt hj_find
    simp only [colorNat, hj_find]
    exact (hinv (v + 1) v (Nat.lt_succ_self v) hv).2.1 ⟨j, hj_lt⟩
  let c : G.graph.HalfEdge → Λ := fun he ↦
    eΛ.symm ⟨colorNat he.1.1.1 he.1.2.1, hcolorNat_lt he.1.1.2 he.1.2.2 he.2⟩
  refine ⟨c, ?_, ?_⟩
  · rw [isComputableColoring_iff]
    intro σ
    rw [computablePred_iff_computable_decide]
    have hpred : (fun p : ℕ × ℕ ↦ decide (∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E)
        (h : G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩), c ⟨(⟨p.1, hx⟩, ⟨p.2, he⟩), h⟩ = σ)) =
        fun p ↦ graphIncBool G p.1 p.2 && (colorNat p.1 p.2 == (eΛ σ).val) := by
      funext ⟨v, e⟩
      by_cases hinc : ∃ (hx : v ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨v, hx⟩ ⟨e, he⟩
      · obtain ⟨hx, he, h⟩ := hinc
        have hb : graphIncBool G v e = true := (graphIncBool_eq_true G).mpr ⟨hx, he, h⟩
        simp only [hb, Bool.true_and, c]
        rcases eq_or_ne (colorNat v e) (eΛ σ).val with hval | hval
        · have hceq : eΛ.symm ⟨colorNat v e, hcolorNat_lt hx he h⟩ = σ :=
            eΛ.injective (by simp [hval])
          rw [beq_iff_eq.mpr hval, decide_eq_true_iff]
          exact ⟨hx, he, h, hceq⟩
        · have hcne : eΛ.symm ⟨colorNat v e, hcolorNat_lt hx he h⟩ ≠ σ := fun heq ↦
            hval (congrArg Fin.val (by simpa using congrArg eΛ heq))
          rw [beq_eq_false_iff_ne.mpr hval, decide_eq_false_iff_not]
          rintro ⟨_, _, _, heq⟩
          exact hcne heq
      · have hb : graphIncBool G v e = false :=
          Bool.eq_false_iff.mpr (by simpa [graphIncBool_eq_true] using hinc)
        have hno : ¬ ∃ (hx : v ∈ G.V) (he : e ∈ G.E) (h : G.graph.inc ⟨v, hx⟩ ⟨e, he⟩),
            c ⟨(⟨v, hx⟩, ⟨e, he⟩), h⟩ = σ := fun ⟨hx, he, h, _⟩ ↦ hinc ⟨hx, he, h⟩
        simp [hb, hno]
    rw [hpred]
    exact comp_and ((computable_graphIncBool G).comp Computable.fst Computable.snd)
      (comp_nat_beq.comp (hcompColorNat.comp Computable.fst Computable.snd)
        (Computable.const (eΛ σ).val))
  · rw [LCL.isColoring_iff]
    refine ⟨fun x ↦ ?_, fun e x y hx hy hxy ↦ ?_⟩
    · rcases x with ⟨v, hv⟩
      have hvLen : (graphIncList G v).length = Δ := hincList_len hv
      have hinc_port : ∀ j : Fin Δ,
          ∃ he : ((graphIncList G v)[j.val]'(by omega)) ∈ G.E,
            G.graph.inc ⟨v, hv⟩ ⟨(graphIncList G v)[j.val]'(by omega), he⟩ := by
        intro j
        obtain ⟨_, he, hinc⟩ := (mem_graphIncList G).mp
          (List.getElem_mem (show j.val < (graphIncList G v).length by omega))
        exact ⟨he, hinc⟩
      let f : Fin Δ → {e : ℕ // e ∈ G.E} := fun j ↦
        ⟨(graphIncList G v)[j.val]'(by omega), (hinc_port j).1⟩
      have hf_inc : ∀ j : Fin Δ, G.graph.inc ⟨v, hv⟩ (f j) := fun j ↦ (hinc_port j).2
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        have hval := congrArg Subtype.val heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_graphIncList G v)).mp hval)
      rw [LCL.vertexColors_eq_map_of_bij G.graph c ⟨v, hv⟩ f hf_inc hf_inj (Fintype.card_fin Δ)]
      refine ((hinv (v + 1) v (Nat.lt_succ_self v) hv).2.2
        (fun j ↦ c ⟨(⟨v, hv⟩, f j), hf_inc j⟩) ?_).1
      intro j
      simp only [c, Equiv.apply_symm_apply]
      have he_mem : (f j).1 ∈ graphIncList G v := List.getElem_mem (by omega)
      obtain ⟨j₀, hj₀_lt, hj₀_find, hj₀_get⟩ :=
        list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G v) he_mem
      rw [hvLen] at hj₀_lt hj₀_find
      have hj₀_eq : j₀ = j.val := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj₀_get
        exact (List.Nodup.getElem_inj_iff (nodup_graphIncList G v)).mp hj₀_get
      simp [colorNat, hj₀_find, hj₀_eq, rowAt]
    · rcases e with ⟨e, he⟩
      rcases x with ⟨u, hu⟩
      rcases y with ⟨v, hv⟩
      have huv_ne : u ≠ v := fun h ↦ hxy (Subtype.ext h)
      have hpair_lt : ∀ (a b : ℕ) (ha : a ∈ G.V) (hb : b ∈ G.V)
          (hinc_a : G.graph.inc ⟨a, ha⟩ ⟨e, he⟩) (hinc_b : G.graph.inc ⟨b, hb⟩ ⟨e, he⟩),
          a < b →
          ({c ⟨(⟨b, hb⟩, ⟨e, he⟩), hinc_b⟩, c ⟨(⟨a, ha⟩, ⟨e, he⟩), hinc_a⟩} :
            Multiset Λ) ∈ P.E := by
        intro a b ha hb hinc_a hinc_b hab
        have haLen : (graphIncList G a).length = Δ := hincList_len ha
        have hbLen : (graphIncList G b).length = Δ := hincList_len hb
        obtain ⟨ja, hja_lt, hja_find, hja_get⟩ :=
          list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G a)
            ((mem_graphIncList G).mpr ⟨ha, he, hinc_a⟩)
        obtain ⟨jb, hjb_lt, hjb_find, hjb_get⟩ :=
          list_getElem?_eq_some_iff_mem_range_find (nodup_graphIncList G b)
            ((mem_graphIncList G).mpr ⟨hb, he, hinc_b⟩)
        rw [haLen] at hja_lt hja_find
        rw [hbLen] at hjb_lt hjb_find
        let colB : Fin Δ → Λ := fun j ↦
          eΛ.symm ⟨((rowAt b)[j.val]?).getD 0, (hinv (b + 1) b (Nat.lt_succ_self b) hb).2.1 j⟩
        have hcolB_eq : ∀ j : Fin Δ, (eΛ (colB j)).val = ((rowAt b)[j.val]?).getD 0 := by
          intro j; simp [colB]
        have hcb : c ⟨(⟨b, hb⟩, ⟨e, he⟩), hinc_b⟩ = colB ⟨jb, hjb_lt⟩ := by
          apply eΛ.injective; apply Fin.ext
          simp [c, colB, colorNat, hjb_find, rowAt]
        have hca : (eΛ (c ⟨(⟨a, ha⟩, ⟨e, he⟩), hinc_a⟩)).val = ((rowAt a)[ja]?).getD 0 := by
          simp [c, colorNat, hja_find, rowAt]
        rw [hcb]
        exact ((hinv (b + 1) b (Nat.lt_succ_self b) hb).2.2 colB hcolB_eq).2.1
          ⟨jb, hjb_lt⟩ a hab e hjb_get ((graphIncBool_eq_true G).mpr ⟨ha, he, hinc_a⟩)
          ⟨ja, hja_lt⟩ hja_get _ hca
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · rw [Multiset.pair_comm]
        exact hpair_lt u v hu hv hx hy huv
      · exact hpair_lt v u hv hu hy hx hvu

/-- Corollary of `prop:greedytocomp`: every greedy LCL belongs to `COMPUTABLE`. -/
theorem inCOMPUTABLE_of_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ]
    {P : LCL Δ Λ} (hgreedy : IsGreedy hΔ P) : InCOMPUTABLE P := by
  rw [inCOMPUTABLE_iff]
  intro G _
  exact exists_computable_coloring_of_isGreedy hΔ hgreedy G

/-! ### Proposition `prop:greedytocts`: Greedy LCLs on Continuous `Δ`-Regular Graphs -/

/-- Proposition `prop:greedytocts` (repaired from the typographical "computable" in the source to
"continuous"): every greedy LCL on `Δ`-regular graphs admits a continuous `P`-coloring on every
continuous truly `Δ`-regular graph on a Polish space (without assuming acyclicity). -/
theorem exists_continuous_coloring_of_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} (hgreedy : IsGreedy hΔ P)
    {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (G : SimpleGraph X) (hreg : RegGraph.IsTrulyRegularSimpleGraph Δ G)
    (hcts : G.IsContinuousGraph) :
    ∃ c : RegGraph.DirectedEdge G → Λ,
      IsContinuousColoring G c ∧ P.IsSimpleGraphColoring G hreg c := by
  classical
  obtain ⟨S, hS⟩ := (isGreedy_iff hΔ P).mp hgreedy
  have hΛ : Nonempty Λ := nonempty_of_isGreedySet hΔ hS
  let σ₀ : Λ := Classical.choice hΛ
  obtain ⟨d, hd_lc, hd_prop⟩ :=
    hcts.exists_locallyConstant_coloring_nat_of_hasBoundedDegree hreg.hasBoundedDegree
  obtain ⟨ν, hν_cont, hν_bij⟩ :=
    hcts.exists_continuous_neighbor_selectors_of_regular
      fun x ↦ ⟨hreg.finite_neighborSet x, hreg.ncard_neighborSet x⟩
  have hν_adj : ∀ (x : X) (i : Fin Δ), G.Adj x (ν i x) := by
    intro x i
    have hmem : ν i x ∈ G.neighborSet x := by
      rw [← (hν_bij x).2]
      exact Set.mem_range_self i
    exact hmem
  have hν_exists_port : ∀ {x y : X}, G.Adj x y → ∃ i : Fin Δ, ν i x = y := by
    intro x y hxy
    have hmem : y ∈ Set.range (fun i : Fin Δ ↦ ν i x) := by
      rw [(hν_bij x).2]
      exact hxy
    exact hmem
  let portOf : ∀ (x y : X), G.Adj x y → Fin Δ := fun x y hxy ↦
    Classical.choose (hν_exists_port hxy)
  have hν_portOf : ∀ {x y : X} (hxy : G.Adj x y), ν (portOf x y hxy) x = y :=
    fun hxy ↦ Classical.choose_spec (hν_exists_port hxy)
  have hportOf_eq : ∀ {x y : X} (hxy : G.Adj x y) (i : Fin Δ),
      ν i x = y → portOf x y hxy = i := by
    intro x y hxy i hi
    exact (hν_bij x).1 ((hν_portOf hxy).trans hi.symm)
  have hportOf_self : ∀ (x : X) (i : Fin Δ), portOf x (ν i x) (hν_adj x i) = i :=
    fun x i ↦ hportOf_eq (hν_adj x i) i rfl
  have hopen_port_eq : ∀ i : Fin Δ,
      IsOpen {e : RegGraph.DirectedEdge G | ν i e.1.1 = e.1.2} := by
    intro i
    have hclosed_all : ∀ j : Fin Δ,
        IsClosed {e : RegGraph.DirectedEdge G | ν j e.1.1 = e.1.2} := fun j ↦
      isClosed_eq ((hν_cont j).comp (continuous_fst.comp continuous_subtype_val))
        (continuous_snd.comp continuous_subtype_val)
    have hcompl : {e : RegGraph.DirectedEdge G | ν i e.1.1 = e.1.2}ᶜ =
        ⋃ j ∈ Finset.univ.erase i, {e : RegGraph.DirectedEdge G | ν j e.1.1 = e.1.2} := by
      ext e
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · intro hne
        obtain ⟨j, hj⟩ := hν_exists_port e.2
        exact ⟨j, fun hji ↦ hne (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hi
        exact hji ((hν_bij e.1.1).1 (hj.trans hi.symm))
    rw [← isClosed_compl_iff, hcompl]
    exact (Finset.univ.erase i).finite_toSet.isClosed_biUnion fun j _ ↦ hclosed_all j
  let stageColor : ℕ → X → Fin Δ → Λ :=
    Nat.rec (fun _ _ ↦ σ₀) fun n prev x ↦
      if d x = n then
        greedyPortStep hΔ hS fun i ↦
          if d (ν i x) < n then
            some (prev (ν i x) (portOf (ν i x) x (hν_adj x i).symm))
          else none
      else prev x
  have hstage_eq_of_lt : ∀ {n m : ℕ} {x : X}, d x < n → n ≤ m →
      stageColor m x = stageColor n x := by
    intro n m x hlt hle
    induction hle with
    | refl => rfl
    | @step k hnk ih =>
      have hne : d x ≠ k := Nat.ne_of_lt (lt_of_lt_of_le hlt hnk)
      change (if d x = k then _ else stageColor k x) = stageColor n x
      simp [hne, ih]
  have hstage_lc : ∀ n : ℕ, IsLocallyConstant (stageColor n) := by
    intro n
    induction n with
    | zero => exact IsLocallyConstant.const (fun _ ↦ σ₀)
    | succ n ih =>
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      by_cases hdx : d x = n
      · have hopen_d : IsOpen (d ⁻¹' {n}) := hd_lc.isOpen_fiber n
        have hopen_i : ∀ i : Fin Δ, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
            ∀ y ∈ U,
              (if d (ν i y) < n then
                some (stageColor n (ν i y) (portOf (ν i y) y (hν_adj y i).symm))
              else (none : Option Λ)) =
              (if d (ν i x) < n then
                some (stageColor n (ν i x) (portOf (ν i x) x (hν_adj x i).symm))
              else none) := by
          intro i
          have hdi_open : IsOpen ((d ∘ ν i) ⁻¹' {d (ν i x)}) :=
            (hd_lc.isOpen_fiber (d (ν i x))).preimage (hν_cont i)
          by_cases hlt : d (ν i x) < n
          · set j : Fin Δ := portOf (ν i x) x (hν_adj x i).symm
            have hmap_cont : Continuous (fun y : X ↦
                (⟨(ν i y, y), (hν_adj y i).symm⟩ : RegGraph.DirectedEdge G)) :=
              Continuous.subtype_mk ((hν_cont i).prodMk continuous_id) _
            have hj_open : IsOpen {y : X | ν j (ν i y) = y} :=
              (hopen_port_eq j).preimage hmap_cont
            have hsc_open : IsOpen ((stageColor n ∘ ν i) ⁻¹' {stageColor n (ν i x)}) :=
              (ih.isOpen_fiber (stageColor n (ν i x))).preimage (hν_cont i)
            refine ⟨((d ∘ ν i) ⁻¹' {d (ν i x)}) ∩ {y : X | ν j (ν i y) = y} ∩
                ((stageColor n ∘ ν i) ⁻¹' {stageColor n (ν i x)}),
              (hdi_open.inter hj_open).inter hsc_open,
              ⟨⟨rfl, hν_portOf (hν_adj x i).symm⟩, rfl⟩, ?_⟩
            rintro y ⟨⟨hdy, hjy⟩, hscy⟩
            have hdy_eq : d (ν i y) = d (ν i x) := hdy
            have hport_eq : portOf (ν i y) y (hν_adj y i).symm = j :=
              hportOf_eq (hν_adj y i).symm j hjy
            have hsc_eq : stageColor n (ν i y) = stageColor n (ν i x) := hscy
            simp [hdy_eq, hlt, hport_eq, hsc_eq, j]
          · refine ⟨(d ∘ ν i) ⁻¹' {d (ν i x)}, hdi_open, rfl, ?_⟩
            intro y hdy
            have hdy_eq : d (ν i y) = d (ν i x) := hdy
            simp [hdy_eq, hlt]
        choose U hUo hxU hUeq using hopen_i
        let W : Set X := (d ⁻¹' {n}) ∩ ⋂ i : Fin Δ, U i
        have hWo : IsOpen W := hopen_d.inter (isOpen_iInter_of_finite hUo)
        have hxW : x ∈ W := ⟨hdx, mem_iInter.mpr hxU⟩
        filter_upwards [hWo.mem_nhds hxW] with y hy
        have hdy : d y = n := hy.1
        have hpre_eq :
            (fun i : Fin Δ ↦ if d (ν i y) < n then
              some (stageColor n (ν i y) (portOf (ν i y) y (hν_adj y i).symm)) else none) =
            (fun i : Fin Δ ↦ if d (ν i x) < n then
              some (stageColor n (ν i x) (portOf (ν i x) x (hν_adj x i).symm)) else none) :=
          funext fun i ↦ hUeq i y (mem_iInter.mp hy.2 i)
        change (if d y = n then greedyPortStep hΔ hS fun i ↦
            if d (ν i y) < n then
              some (stageColor n (ν i y) (portOf (ν i y) y (hν_adj y i).symm)) else none
          else stageColor n y) =
          (if d x = n then greedyPortStep hΔ hS fun i ↦
            if d (ν i x) < n then
              some (stageColor n (ν i x) (portOf (ν i x) x (hν_adj x i).symm)) else none
          else stageColor n x)
        simp only [hdy, hdx, ↓reduceIte, hpre_eq]
      · have hUo : IsOpen ((d ⁻¹' {d x}) ∩ (stageColor n ⁻¹' {stageColor n x})) :=
          (hd_lc.isOpen_fiber (d x)).inter (ih.isOpen_fiber (stageColor n x))
        filter_upwards [hUo.mem_nhds ⟨rfl, rfl⟩] with y hy
        have hdy : d y = d x := hy.1
        have hsc : stageColor n y = stageColor n x := hy.2
        change (if d y = n then _ else stageColor n y) = (if d x = n then _ else stageColor n x)
        simp [hdy, hdx, hsc]
  have hstage_inv : ∀ n : ℕ, ∀ x : X, d x < n →
      (Finset.univ : Finset (Fin Δ)).val.map (stageColor n x) ∈ P.V ∧
      (∀ i : Fin Δ, d (ν i x) < d x →
        ({stageColor n x i,
          stageColor n (ν i x) (portOf (ν i x) x (hν_adj x i).symm)} : Multiset Λ) ∈ P.E) ∧
      (∀ i : Fin Δ, d x < d (ν i x) → stageColor n x i ∈ S) := by
    intro n
    induction n with
    | zero => intro x hx; omega
    | succ n ih =>
      intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
      · have hxs : stageColor (n + 1) x = stageColor n x :=
          hstage_eq_of_lt hlt (Nat.le_succ n)
        obtain ⟨hV, hE, hS_ih⟩ := ih x hlt
        refine ⟨hxs ▸ hV, fun i hdi ↦ ?_, fun i hdi ↦ hxs ▸ hS_ih i hdi⟩
        have hys : stageColor (n + 1) (ν i x) = stageColor n (ν i x) :=
          hstage_eq_of_lt (lt_trans hdi hlt) (Nat.le_succ n)
        rw [hxs, hys]
        exact hE i hdi
      · let pre : Fin Δ → Option Λ := fun i ↦
          if d (ν i x) < n then
            some (stageColor n (ν i x) (portOf (ν i x) x (hν_adj x i).symm))
          else none
        have hpre_S : ∀ i σ, pre i = some σ → σ ∈ S := by
          intro i σ hiσ
          dsimp only [pre] at hiσ
          by_cases hlt : d (ν i x) < n
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hiσ
            have hlt_back : d (ν i x) < d (ν (portOf (ν i x) x (hν_adj x i).symm) (ν i x)) := by
              rw [hν_portOf (hν_adj x i).symm, heq]
              exact hlt
            rw [← hiσ]
            exact (ih (ν i x) hlt).2.2 _ hlt_back
          · simp [hlt] at hiσ
        have hsc_x : stageColor (n + 1) x = greedyPortStep hΔ hS pre := by
          change (if d x = n then greedyPortStep hΔ hS pre else stageColor n x) = _
          simp [heq]
        have hspec := greedyPortStep_spec hΔ hS pre hpre_S
        refine ⟨hsc_x ▸ hspec.1, fun i hdi ↦ ?_, fun i hdi ↦ ?_⟩
        · have hdi_n : d (ν i x) < n := by omega
          have hys : stageColor (n + 1) (ν i x) = stageColor n (ν i x) :=
            hstage_eq_of_lt hdi_n (Nat.le_succ n)
          have hpre_i : pre i =
              some (stageColor n (ν i x) (portOf (ν i x) x (hν_adj x i).symm)) := by
            simp [pre, hdi_n]
          rw [hsc_x, hys]
          exact hspec.2.1 i _ hpre_i
        · have hnotlt : ¬ d (ν i x) < n := by omega
          have hpre_i : pre i = none := by simp [pre, hnotlt]
          rw [hsc_x]
          exact hspec.2.2 i hpre_i
  let c : RegGraph.DirectedEdge G → Λ := fun e ↦
    stageColor (d e.1.1 + 1) e.1.1 (portOf e.1.1 e.1.2 e.2)
  refine ⟨c, ?_, ?_⟩
  · rw [isContinuousColoring_iff]
    intro σ
    rw [isOpen_iff_forall_mem_open]
    intro e₀ he₀
    set n₀ : ℕ := d e₀.1.1
    set i₀ : Fin Δ := portOf e₀.1.1 e₀.1.2 e₀.2
    let U : Set (RegGraph.DirectedEdge G) :=
      ((fun e : RegGraph.DirectedEdge G ↦ e.1.1) ⁻¹' (d ⁻¹' {n₀})) ∩
      {e : RegGraph.DirectedEdge G | ν i₀ e.1.1 = e.1.2} ∩
      ((fun e : RegGraph.DirectedEdge G ↦ e.1.1) ⁻¹'
        (stageColor (n₀ + 1) ⁻¹' {stageColor (n₀ + 1) e₀.1.1}))
    have hcont_fst : Continuous (fun e : RegGraph.DirectedEdge G ↦ e.1.1) :=
      continuous_fst.comp continuous_subtype_val
    refine ⟨U, ?_, ?_, ?_⟩
    · intro e he
      have hde : d e.1.1 = n₀ := he.1.1
      have hport : portOf e.1.1 e.1.2 e.2 = i₀ := hportOf_eq e.2 i₀ he.1.2
      have hsc : stageColor (n₀ + 1) e.1.1 = stageColor (n₀ + 1) e₀.1.1 := he.2
      change stageColor (d e.1.1 + 1) e.1.1 (portOf e.1.1 e.1.2 e.2) = σ
      rw [hde, hport, hsc]
      exact he₀
    · exact (((hd_lc.isOpen_fiber n₀).preimage hcont_fst).inter (hopen_port_eq i₀)).inter
        (((hstage_lc (n₀ + 1)).isOpen_fiber _).preimage hcont_fst)
    · exact ⟨⟨rfl, hν_portOf e₀.2⟩, rfl⟩
  · rw [LCL.isSimpleGraphColoring_iff]
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [LCL.sgVertexColors_eq_map_of_bij G hreg c x (fun i ↦ ν i x) (hν_adj x)
        (hν_bij x).1 (Fintype.card_fin Δ)]
      have hfun : (fun i : Fin Δ ↦ c ⟨(x, ν i x), hν_adj x i⟩) =
          stageColor (d x + 1) x := by
        funext i
        simp only [c, hportOf_self x i]
      rw [hfun]
      exact (hstage_inv (d x + 1) x (Nat.lt_succ_self (d x))).1
    · have hne : d x ≠ d y := hd_prop hxy
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcy : c ⟨(y, x), hxy.symm⟩ =
            stageColor (d y + 1) y (portOf y x hxy.symm) := rfl
        have hcx : c ⟨(x, y), hxy⟩ =
            stageColor (d y + 1) x (portOf x y hxy) := by
          change stageColor (d x + 1) x (portOf x y hxy) = _
          rw [hstage_eq_of_lt (Nat.lt_succ_self (d x)) (Nat.succ_le_succ hlt.le)]
        set j : Fin Δ := portOf y x hxy.symm
        have hνj : ν j y = x := hν_portOf hxy.symm
        have hport_back : portOf (ν j y) y (hν_adj y j).symm = portOf x y hxy :=
          hportOf_eq (hν_adj y j).symm _ (by rw [hνj]; exact hν_portOf hxy)
        have hE := (hstage_inv (d y + 1) y (Nat.lt_succ_self (d y))).2.1 j (hνj.symm ▸ hlt)
        rw [Multiset.pair_comm, hcy, hcx]
        simpa only [hνj, hport_back] using hE
      · have hcx : c ⟨(x, y), hxy⟩ =
            stageColor (d x + 1) x (portOf x y hxy) := rfl
        have hcy : c ⟨(y, x), hxy.symm⟩ =
            stageColor (d x + 1) y (portOf y x hxy.symm) := by
          change stageColor (d y + 1) y (portOf y x hxy.symm) = _
          rw [hstage_eq_of_lt (Nat.lt_succ_self (d y)) (Nat.succ_le_succ hgt.le)]
        set i : Fin Δ := portOf x y hxy
        have hνi : ν i x = y := hν_portOf hxy
        have hport_back : portOf (ν i x) x (hν_adj x i).symm = portOf y x hxy.symm :=
          hportOf_eq (hν_adj x i).symm _ (by rw [hνi]; exact hν_portOf hxy.symm)
        have hE := (hstage_inv (d x + 1) x (Nat.lt_succ_self (d x))).2.1 i (hνi.symm ▸ hgt)
        rw [hcx, hcy]
        simpa only [hνi, hport_back] using hE

/-- Corollary of `prop:greedytocts`: every greedy LCL belongs to `CONTINUOUS`. -/
theorem inCONTINUOUS_of_isGreedy {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} (hgreedy : IsGreedy hΔ P) : InCONTINUOUS P := by
  rw [inCONTINUOUS_iff]
  intro X _ _ G hreg _ hcts
  exact exists_continuous_coloring_of_isGreedy hΔ hgreedy G hreg hcts

end Papers.arxiv_2208_06689
