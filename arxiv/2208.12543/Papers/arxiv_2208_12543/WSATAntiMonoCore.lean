module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.WSATNNF
import Mathlib.Data.List.GetD

/-!
# Anti-Monotone Selector Expansion for Formula Trees

Step 2 of the Abrahamson–Downey–Fellows reduction from `WeightedFormulaSAT` to
`WeightedAntiMonotoneSAT`: given an NNF formula tree `nnf` on `n` variables and target weight
`1 ≤ k ≤ n`, `nnfToAntiMono n k nnf` produces an anti-monotone formula tree on `k * n` variables
`y_{p, u}` (`p < k`, `u < n`) with pairwise anti-monotone conflict clauses enforcing a strictly
increasing `k`-tuple `u_0 < ⋯ < u_{k-1} < n`, and per-node positive/negative literal gadgets.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity

public section

/-- Block size `B = k * (n + 1) + 1` for each node of the NNF tree. -/
@[expose] def amBlockSize (n k : ℕ) : ℕ := k * (n + 1) + 1

theorem amBlockSize_eq (n k : ℕ) :
    amBlockSize n k = (k * (n + 1) + 1) := rfl

/-- Output slot index of NNF node `i` inside the expanded anti-monotone tree. -/
@[expose] def amOutIdx (n k i : ℕ) : ℕ := i * amBlockSize n k + k * (n + 1)

theorem amOutIdx_eq (n k i : ℕ) :
    amOutIdx n k i = (i * amBlockSize n k + k * (n + 1)) := rfl

/-- Ordered conflict pairs `((p₁, u₁), (p₂, u₂))` enforcing that a weight-`k` assignment on
`k * n` variables `y_{p, u}` picks a strictly increasing `k`-tuple `u_0 < ⋯ < u_{k-1} < n`. -/
@[expose] def selPairs (k n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range k).flatMap fun p₁ =>
    (List.range n).flatMap fun u₁ =>
      (List.range k).flatMap fun p₂ =>
        ((List.range n).filter fun u₂ =>
          (p₁ == p₂ && decide (u₁ < u₂)) ||
            (decide (p₁ < p₂) && decide (u₂ ≤ u₁))).map fun u₂ =>
          ((p₁, u₁), (p₂, u₂))

theorem selPairs_eq (k n : ℕ) :
    selPairs k n = (
  (List.range k).flatMap fun p₁ =>
    (List.range n).flatMap fun u₁ =>
      (List.range k).flatMap fun p₂ =>
        ((List.range n).filter fun u₂ =>
          (p₁ == p₂ && decide (u₁ < u₂)) ||
            (decide (p₁ < p₂) && decide (u₂ ≤ u₁))).map fun u₂ =>
          ((p₁, u₁), (p₂, u₂))
    ) := rfl

/-- Single fixed-size block of length `amBlockSize n k` translating NNF node `(nd, i)`. -/
@[expose] def amNodeBlock (n k i : ℕ) (nd : FormulaNode) : List FormulaNode :=
  let B := amBlockSize n k
  let base := i * B
  let v := (nd.1 - 3) / 2
  let isNegLit := !decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide (v < n)
  let isPosLit := !decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide (v < n)
  let subBlocks : List FormulaNode :=
    (List.range k).flatMap fun p =>
      let sbase := base + p * (n + 1)
      let leaves : List FormulaNode :=
        (List.range n).map fun w =>
          if isNegLit then (if w == 0 then (3 + 2 * (p * n + v), []) else (0, []))
          else if isPosLit then (3 + 2 * (p * n + w), [])
          else (0, [])
      let agg : FormulaNode :=
        if isNegLit then (0, [sbase])
        else if isPosLit then (0, ((List.range n).filter (· != v)).map (sbase + ·))
        else (0, [])
      leaves ++ [agg]
  let outNode : FormulaNode :=
    if nd.1 == 0 then (0, nd.2.map (amOutIdx n k))
    else if nd.1 == 1 then (1, nd.2.map (amOutIdx n k))
    else if (nd.1 - 3) % 2 == 0 then
      if decide (v < n) then (0, (List.range k).map fun p => base + p * (n + 1) + n)
      else (0, [])
    else
      if decide (v < n) then (1, (List.range k).map fun p => base + p * (n + 1) + n)
      else (1, [])
  subBlocks ++ [outNode]

theorem amNodeBlock_eq (n k i : ℕ) (nd : FormulaNode) :
    amNodeBlock n k i nd = (
  let B := amBlockSize n k
  let base := i * B
  let v := (nd.1 - 3) / 2
  let isNegLit := !decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide (v < n)
  let isPosLit := !decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide (v < n)
  let subBlocks : List FormulaNode :=
    (List.range k).flatMap fun p =>
      let sbase := base + p * (n + 1)
      let leaves : List FormulaNode :=
        (List.range n).map fun w =>
          if isNegLit then (if w == 0 then (3 + 2 * (p * n + v), []) else (0, []))
          else if isPosLit then (3 + 2 * (p * n + w), [])
          else (0, [])
      let agg : FormulaNode :=
        if isNegLit then (0, [sbase])
        else if isPosLit then (0, ((List.range n).filter (· != v)).map (sbase + ·))
        else (0, [])
      leaves ++ [agg]
  let outNode : FormulaNode :=
    if nd.1 == 0 then (0, nd.2.map (amOutIdx n k))
    else if nd.1 == 1 then (1, nd.2.map (amOutIdx n k))
    else if (nd.1 - 3) % 2 == 0 then
      if decide (v < n) then (0, (List.range k).map fun p => base + p * (n + 1) + n)
      else (0, [])
    else
      if decide (v < n) then (1, (List.range k).map fun p => base + p * (n + 1) + n)
      else (1, [])
  subBlocks ++ [outNode]
    ) := rfl

/-- Expand an NNF formula tree `nnf` (for `1 ≤ k ≤ n`, `nnf ≠ []`) into an anti-monotone formula
tree on `k * n` variables. -/
@[expose] def nnfToAntiMono (n k : ℕ) (nnf : List FormulaNode) : List FormulaNode :=
  let B := amBlockSize n k
  let body := (List.range nnf.length).flatMap fun i => amNodeBlock n k i (nnf.getD i (0, []))
  let off := nnf.length * B
  let pairs := selPairs k n
  let selNodes := (List.range pairs.length).flatMap fun j =>
    let pr := pairs.getD j ((0, 0), (0, 0))
    let qbase := off + 3 * j
    [(3 + 2 * (pr.1.1 * n + pr.1.2), []),
     (3 + 2 * (pr.2.1 * n + pr.2.2), []),
     (1, [qbase, qbase + 1])]
  let root : FormulaNode :=
    (0, amOutIdx n k (nnf.length - 1) ::
      (List.range pairs.length).map fun j => off + 3 * j + 2)
  body ++ selNodes ++ [root]

theorem nnfToAntiMono_eq (n k : ℕ) (nnf : List FormulaNode) :
    nnfToAntiMono n k nnf = (
  let B := amBlockSize n k
  let body := (List.range nnf.length).flatMap fun i => amNodeBlock n k i (nnf.getD i (0, []))
  let off := nnf.length * B
  let pairs := selPairs k n
  let selNodes := (List.range pairs.length).flatMap fun j =>
    let pr := pairs.getD j ((0, 0), (0, 0))
    let qbase := off + 3 * j
    [(3 + 2 * (pr.1.1 * n + pr.1.2), []),
     (3 + 2 * (pr.2.1 * n + pr.2.2), []),
     (1, [qbase, qbase + 1])]
  let root : FormulaNode :=
    (0, amOutIdx n k (nnf.length - 1) ::
      (List.range pairs.length).map fun j => off + 3 * j + 2)
  body ++ selNodes ++ [root]
    ) := rfl

private theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, hf a List.mem_cons_self,
      ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    simp [Nat.succ_mul]; omega

private theorem flatMap_const_getElem {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hm : 0 < m) (hf : ∀ a ∈ l, (f a).length = m)
    {j : ℕ} (hj : j < (l.flatMap f).length) :
    (l.flatMap f)[j] =
      (f (l[j / m]'(by
        rw [flatMap_const_length l f m hf] at hj
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))))[j % m]'(by
          rw [hf _ (List.getElem_mem _)]; exact Nat.mod_lt _ hm) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    have hfa : (f a).length = m := hf a List.mem_cons_self
    simp only [List.flatMap_cons]
    by_cases hlt : j < m
    · rw [List.getElem_append_left (by omega)]
      have hd : j / m = 0 := Nat.div_eq_of_lt hlt
      have hr : j % m = j := Nat.mod_eq_of_lt hlt
      simp only [hd, hr, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by omega)]
      have hge : m ≤ j := Nat.le_of_not_lt hlt
      have hj' : j - m < (t.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hfa] at hj; omega
      have hrec := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hj'
      have hd : j / m = (j - m) / m + 1 := by
        have := Nat.div_eq_sub_div hm hge; omega
      have hr : j % m = (j - m) % m := by
        have := Nat.mod_eq_sub_mod hge; omega
      simpa only [hfa, hd, hr, List.getElem_cons_succ] using hrec

private theorem amNodeBlock_length (n k i : ℕ) (nd : FormulaNode) :
    (amNodeBlock n k i nd).length = amBlockSize n k := by
  unfold amNodeBlock amBlockSize
  rw [List.length_append, List.length_singleton, flatMap_const_length _ _ (n + 1)]
  · simp
  · intro p _; simp

private theorem amNodeBlock_antiMono (n k i : ℕ) (nd : FormulaNode) :
    ∀ x ∈ amNodeBlock n k i nd, x.1 = 0 ∨ x.1 = 1 ∨ (3 ≤ x.1 ∧ (x.1 - 3) % 2 = 0) := by
  intro x hx
  unfold amNodeBlock at hx
  rcases List.mem_append.1 hx with hsub | hout
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 hsub
    rcases List.mem_append.1 hp with hlf | hagg
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hlf
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · simp only [List.mem_singleton] at hagg; subst hagg
      split_ifs <;> exact Or.inl rfl
  · simp only [List.mem_singleton] at hout; subst hout
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

theorem nnfToAntiMono_antiMono (n k : ℕ) (nnf : List FormulaNode) :
    IsAntiMonotoneFormula (nnfToAntiMono n k nnf) := by
  intro x hx
  unfold nnfToAntiMono at hx
  rcases List.mem_append.1 hx with h1 | hroot
  · rcases List.mem_append.1 h1 with hbody | hsel
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hbody
      exact amNodeBlock_antiMono n k i _ x hi
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hsel
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl rfl)
  · simp only [List.mem_singleton] at hroot; subst hroot
    exact Or.inl rfl

theorem nnfToAntiMono_length (n k : ℕ) (nnf : List FormulaNode) :
    (nnfToAntiMono n k nnf).length =
      nnf.length * amBlockSize n k + 3 * (selPairs k n).length + 1 := by
  unfold nnfToAntiMono
  rw [List.length_append, List.length_append, List.length_singleton,
    flatMap_const_length _ _ (amBlockSize n k) (fun i _ => amNodeBlock_length n k i _),
    flatMap_const_length _ _ 3 (fun j _ => rfl), List.length_range, List.length_range]
  omega

private theorem amNodeBlock_getElem_out (n k i : ℕ) (nd : FormulaNode) :
    (amNodeBlock n k i nd)[k * (n + 1)]'(by rw [amNodeBlock_length]; unfold amBlockSize; omega) =
      (if nd.1 == 0 then (0, nd.2.map (amOutIdx n k))
       else if nd.1 == 1 then (1, nd.2.map (amOutIdx n k))
       else if (nd.1 - 3) % 2 == 0 then
         if decide ((nd.1 - 3) / 2 < n) then
           (0, (List.range k).map fun p => i * amBlockSize n k + p * (n + 1) + n)
         else (0, [])
       else
         if decide ((nd.1 - 3) / 2 < n) then
           (1, (List.range k).map fun p => i * amBlockSize n k + p * (n + 1) + n)
         else (1, [])) := by
  unfold amNodeBlock
  dsimp only
  have hlen : ((List.range k).flatMap fun p =>
      ((List.range n).map fun w =>
        if (!decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
          (if w == 0 then (3 + 2 * (p * n + (nd.1 - 3) / 2), []) else (0, []))
        else if (!decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
          (3 + 2 * (p * n + w), [])
        else (0, [])) ++
      [if (!decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
        (0, [i * amBlockSize n k + p * (n + 1)])
       else if (!decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
        (0, ((List.range n).filter (· != (nd.1 - 3) / 2)).map
          (i * amBlockSize n k + p * (n + 1) + ·))
       else (0, [])]).length = k * (n + 1) := by
    rw [flatMap_const_length _ _ (n + 1) (fun _ _ => by simp), List.length_range]
  rw [List.getElem_append_right (by rw [hlen])]
  simp

private theorem amNodeBlock_getElem_sub (n k i : ℕ) (nd : FormulaNode) {p w : ℕ}
    (hp : p < k) (hw : w ≤ n) :
    (amNodeBlock n k i nd)[p * (n + 1) + w]'(by
      rw [amNodeBlock_length]; unfold amBlockSize
      have : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith) =
      let sbase := i * amBlockSize n k + p * (n + 1)
      let v := (nd.1 - 3) / 2
      let isNegLit := !decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide (v < n)
      let isPosLit := !decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide (v < n)
      if w < n then
        if isNegLit then (if w == 0 then (3 + 2 * (p * n + v), []) else (0, []))
        else if isPosLit then (3 + 2 * (p * n + w), [])
        else (0, [])
      else
        if isNegLit then (0, [sbase])
        else if isPosLit then (0, ((List.range n).filter (· != v)).map (sbase + ·))
        else (0, []) := by
  unfold amNodeBlock
  dsimp only
  have hsublen : ((List.range k).flatMap fun p =>
      ((List.range n).map fun w =>
        if (!decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
          (if w == 0 then (3 + 2 * (p * n + (nd.1 - 3) / 2), []) else (0, []))
        else if (!decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
          (3 + 2 * (p * n + w), [])
        else (0, [])) ++
      [if (!decide (nd.1 < 3) && ((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
        (0, [i * amBlockSize n k + p * (n + 1)])
       else if (!decide (nd.1 < 3) && !((nd.1 - 3) % 2 == 0) && decide ((nd.1 - 3) / 2 < n)) then
        (0, ((List.range n).filter (· != (nd.1 - 3) / 2)).map
          (i * amBlockSize n k + p * (n + 1) + ·))
       else (0, [])]).length = k * (n + 1) := by
    rw [flatMap_const_length _ _ (n + 1) (fun _ _ => by simp), List.length_range]
  have hlt : p * (n + 1) + w < k * (n + 1) := by
    have : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rw [List.getElem_append_left (by rw [hsublen]; exact hlt)]
  rw [flatMap_const_getElem _ _ (n + 1) (Nat.succ_pos n) (fun _ _ => by simp)]
  have hdiv : (p * (n + 1) + w) / (n + 1) = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (p * (n + 1) + w) % (n + 1) = w := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hdiv, hmod, List.getElem_range]
  by_cases hwn : w < n
  · simp only [hwn, ↓reduceIte]
    rw [List.getElem_append_left (by simp [hwn])]
    simp
  · have hweq : w = n := by omega
    subst hweq
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [List.getElem_append_right (by simp)]
    simp

private theorem nnfToAntiMono_getElem_body (n k : ℕ) (nnf : List FormulaNode)
    {idx i r : ℕ} (hidx : idx < (nnfToAntiMono n k nnf).length)
    (heq : idx = i * amBlockSize n k + r) (hi : i < nnf.length) (hr : r < amBlockSize n k) :
    (nnfToAntiMono n k nnf)[idx]'hidx =
      (amNodeBlock n k i nnf[i])[r]'(by rw [amNodeBlock_length]; exact hr) := by
  subst heq
  have hBpos : 0 < amBlockSize n k := by unfold amBlockSize; omega
  have hbody_len : ((List.range nnf.length).flatMap fun i =>
      amNodeBlock n k i (nnf.getD i (0, []))).length = nnf.length * amBlockSize n k := by
    rw [flatMap_const_length _ _ (amBlockSize n k) (fun _ _ => amNodeBlock_length n k _ _),
      List.length_range]
  have hlt_off : i * amBlockSize n k + r < nnf.length * amBlockSize n k := by
    have : (i + 1) * amBlockSize n k ≤ nnf.length * amBlockSize n k :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold nnfToAntiMono at hidx ⊢
  dsimp only at hidx ⊢
  rw [List.getElem_append_left (by simp only [List.length_append, hbody_len]; omega),
    List.getElem_append_left (by rw [hbody_len]; exact hlt_off)]
  rw [flatMap_const_getElem _ _ (amBlockSize n k) hBpos (fun _ _ => amNodeBlock_length n k _ _)]
  have hdiv : (i * amBlockSize n k + r) / amBlockSize n k = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (i * amBlockSize n k + r) % amBlockSize n k = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [hdiv, hmod, List.getElem_range, List.getD_eq_getElem _ _ hi]

private theorem nnfToAntiMono_getElem_sel (n k : ℕ) (nnf : List FormulaNode)
    {idx j r : ℕ} (hidx : idx < (nnfToAntiMono n k nnf).length)
    (heq : idx = nnf.length * amBlockSize n k + 3 * j + r)
    (hj : j < (selPairs k n).length) (hr : r < 3) :
    (nnfToAntiMono n k nnf)[idx]'hidx =
      let pr := (selPairs k n)[j]
      let qbase := nnf.length * amBlockSize n k + 3 * j
      if r = 0 then (3 + 2 * (pr.1.1 * n + pr.1.2), [])
      else if r = 1 then (3 + 2 * (pr.2.1 * n + pr.2.2), [])
      else (1, [qbase, qbase + 1]) := by
  subst heq
  have hbody_len : ((List.range nnf.length).flatMap fun i =>
      amNodeBlock n k i (nnf.getD i (0, []))).length = nnf.length * amBlockSize n k := by
    rw [flatMap_const_length _ _ (amBlockSize n k) (fun _ _ => amNodeBlock_length n k _ _),
      List.length_range]
  have hsel_len : ((List.range (selPairs k n).length).flatMap fun j =>
      let pr := (selPairs k n).getD j ((0, 0), (0, 0))
      let qbase := nnf.length * amBlockSize n k + 3 * j
      [(3 + 2 * (pr.1.1 * n + pr.1.2), []), (3 + 2 * (pr.2.1 * n + pr.2.2), []),
       (1, [qbase, qbase + 1])]).length = 3 * (selPairs k n).length := by
    rw [flatMap_const_length _ _ 3 (fun _ _ => rfl), List.length_range]; omega
  unfold nnfToAntiMono at hidx ⊢
  dsimp only at hidx ⊢
  rw [List.getElem_append_left (by simp only [List.length_append, hbody_len, hsel_len]; omega),
    List.getElem_append_right (by rw [hbody_len]; omega)]
  have hsub : nnf.length * amBlockSize n k + 3 * j + r - nnf.length * amBlockSize n k =
      3 * j + r := by omega
  simp only [hbody_len, hsub]
  rw [flatMap_const_getElem _ _ 3 (by omega) (fun _ _ => rfl)]
  have hdiv : (3 * j + r) / 3 = j := by omega
  have hmod : (3 * j + r) % 3 = r := by omega
  simp only [hdiv, hmod, List.getElem_range, List.getD_eq_getElem _ _ hj]
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private theorem nnfToAntiMono_getElem_root (n k : ℕ) (nnf : List FormulaNode)
    {idx : ℕ} (hidx : idx < (nnfToAntiMono n k nnf).length)
    (heq : idx = nnf.length * amBlockSize n k + 3 * (selPairs k n).length) :
    (nnfToAntiMono n k nnf)[idx]'hidx =
      (0, amOutIdx n k (nnf.length - 1) ::
        (List.range (selPairs k n).length).map fun j =>
          nnf.length * amBlockSize n k + 3 * j + 2) := by
  subst heq
  have hbody_len : ((List.range nnf.length).flatMap fun i =>
      amNodeBlock n k i (nnf.getD i (0, []))).length = nnf.length * amBlockSize n k := by
    rw [flatMap_const_length _ _ (amBlockSize n k) (fun _ _ => amNodeBlock_length n k _ _),
      List.length_range]
  have hsel_len : ((List.range (selPairs k n).length).flatMap fun j =>
      let pr := (selPairs k n).getD j ((0, 0), (0, 0))
      let qbase := nnf.length * amBlockSize n k + 3 * j
      [(3 + 2 * (pr.1.1 * n + pr.1.2), []), (3 + 2 * (pr.2.1 * n + pr.2.2), []),
       (1, [qbase, qbase + 1])]).length = 3 * (selPairs k n).length := by
    rw [flatMap_const_length _ _ 3 (fun _ _ => rfl), List.length_range]; omega
  unfold nnfToAntiMono at hidx ⊢
  dsimp only at hidx ⊢
  rw [List.getElem_append_right (by simp only [List.length_append, hbody_len, hsel_len]; omega)]
  simp

/-- Helper characterizing the exact children and parent-uniqueness of every node in
`nnfToAntiMono n k nnf`. -/
theorem nnfToAntiMono_isFormulaTree {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {nnf : List FormulaNode} (hne : nnf ≠ []) (ht : IsFormulaTree nnf) :
    IsFormulaTree (nnfToAntiMono n k nnf) := by
  have hBpos : 0 < amBlockSize n k := by unfold amBlockSize; omega
  have hnnf_pos : 0 < nnf.length := List.length_pos_of_ne_nil hne
  have hEdge : ∀ (idx : ℕ) (hidx : idx < (nnfToAntiMono n k nnf).length) (c : ℕ),
      c ∈ (nnfToAntiMono n k nnf)[idx].2 →
        c < idx ∧
        (idx < nnf.length * amBlockSize n k →
          let i := idx / amBlockSize n k
          let r := idx % amBlockSize n k
          (r < k * (n + 1) ∧ r % (n + 1) = n ∧
            c / amBlockSize n k = i ∧ c % amBlockSize n k < k * (n + 1) ∧
            (c % amBlockSize n k) / (n + 1) = r / (n + 1) ∧
            (c % amBlockSize n k) % (n + 1) < n) ∨
          (r = k * (n + 1) ∧
            ((c / amBlockSize n k = i ∧ c % amBlockSize n k < k * (n + 1) ∧
              (c % amBlockSize n k) % (n + 1) = n) ∨
             (c / amBlockSize n k < i ∧ c % amBlockSize n k = k * (n + 1) ∧
               ∃ hi : i < nnf.length, c / amBlockSize n k ∈ nnf[i].2)))) ∧
        (nnf.length * amBlockSize n k ≤ idx ∧
            idx < nnf.length * amBlockSize n k + 3 * (selPairs k n).length →
          (idx - nnf.length * amBlockSize n k) % 3 = 2 ∧
          nnf.length * amBlockSize n k ≤ c ∧
          c < nnf.length * amBlockSize n k + 3 * (selPairs k n).length ∧
          (c - nnf.length * amBlockSize n k) / 3 = (idx - nnf.length * amBlockSize n k) / 3 ∧
          (c - nnf.length * amBlockSize n k) % 3 < 2) ∧
        (idx = nnf.length * amBlockSize n k + 3 * (selPairs k n).length →
          c = amOutIdx n k (nnf.length - 1) ∨
          (nnf.length * amBlockSize n k ≤ c ∧
           c < nnf.length * amBlockSize n k + 3 * (selPairs k n).length ∧
           (c - nnf.length * amBlockSize n k) % 3 = 2)) := by
    intro idx hidx c hc
    by_cases h1 : idx < nnf.length * amBlockSize n k
    · have hi : idx / amBlockSize n k < nnf.length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr : idx % amBlockSize n k < amBlockSize n k := Nat.mod_lt _ hBpos
      have hidx_eq : idx = (idx / amBlockSize n k) * amBlockSize n k + idx % amBlockSize n k := by
        have := Nat.div_add_mod idx (amBlockSize n k); nlinarith
      rw [nnfToAntiMono_getElem_body n k nnf hidx hidx_eq hi hr] at hc
      by_cases hsub : idx % amBlockSize n k < k * (n + 1)
      · set p := (idx % amBlockSize n k) / (n + 1)
        set w := (idx % amBlockSize n k) % (n + 1)
        have hp : p < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hw : w ≤ n := by
          have : (idx % amBlockSize n k) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
          omega
        have hpk : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        have hr_eq : idx % amBlockSize n k = p * (n + 1) + w := by
          rw [Nat.mul_comm p (n + 1)]
          exact (Nat.div_add_mod (idx % amBlockSize n k) (n + 1)).symm
        have hsub_nd : (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              idx % amBlockSize n k]'(by rw [amNodeBlock_length]; exact hr) =
            (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              p * (n + 1) + w]'(by rw [amNodeBlock_length]; unfold amBlockSize; nlinarith) := by
          simp only [hr_eq]
        rw [hsub_nd, amNodeBlock_getElem_sub n k (idx / amBlockSize n k) _ hp hw] at hc
        dsimp only at hc
        by_cases hwn : w < n
        · simp only [hwn, ↓reduceIte] at hc
          split_ifs at hc <;> simp at hc
        · have hweq : w = n := by omega
          simp only [hwn, ↓reduceIte] at hc
          split_ifs at hc
          · simp only [List.mem_singleton] at hc
            have hlt : c < idx := by omega
            have hltB : p * (n + 1) < amBlockSize n k := by unfold amBlockSize; nlinarith
            have hcb : c / amBlockSize n k = idx / amBlockSize n k := by
              rw [hc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
                Nat.mul_add_div hBpos, Nat.div_eq_of_lt hltB, Nat.add_zero]
            have hcm : c % amBlockSize n k = p * (n + 1) := by
              rw [hc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k), Nat.mul_add_mod,
                Nat.mod_eq_of_lt hltB]
            refine ⟨hlt, fun _ => Or.inl ⟨hsub, hweq, hcb, by omega, ?_, ?_⟩,
              fun h => by omega, fun h => by omega⟩
            · rw [hcm, Nat.mul_div_cancel _ (Nat.succ_pos n)]
            · rw [hcm, Nat.mul_mod_left]; omega
          · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hc
            have hw'lt : w' < n := List.mem_range.1 (List.mem_filter.1 hw').1
            have hlt : (idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + w' < idx := by
              omega
            have hltB : p * (n + 1) + w' < amBlockSize n k := by unfold amBlockSize; nlinarith
            have hcb : ((idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + w') /
                amBlockSize n k = idx / amBlockSize n k := by
              rw [Nat.add_assoc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
                Nat.mul_add_div hBpos, Nat.div_eq_of_lt hltB, Nat.add_zero]
            have hcm : ((idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + w') %
                amBlockSize n k = p * (n + 1) + w' := by
              rw [Nat.add_assoc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
                Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
            refine ⟨hlt, fun _ => Or.inl ⟨hsub, hweq, hcb, by omega, ?_, ?_⟩,
              fun h => by omega, fun h => by omega⟩
            · rw [hcm, Nat.mul_comm p (n + 1), Nat.mul_add_div (Nat.succ_pos n),
                Nat.div_eq_of_lt (by omega), Nat.add_zero]
            · rw [hcm, Nat.mul_comm p (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              exact hw'lt
          · simp at hc
      · have hreq : idx % amBlockSize n k = k * (n + 1) := by
          have hBdef : amBlockSize n k = k * (n + 1) + 1 := rfl
          omega
        have hout_nd : (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              idx % amBlockSize n k]'(by rw [amNodeBlock_length]; exact hr) =
            (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              k * (n + 1)]'(by rw [amNodeBlock_length]; unfold amBlockSize; omega) := by
          simp only [hreq]
        rw [hout_nd, amNodeBlock_getElem_out] at hc
        split_ifs at hc
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
          have hc₀lt := ht.1 (idx / amBlockSize n k) hi c₀ hc₀
          have hlt : amOutIdx n k c₀ < idx := by
            unfold amOutIdx
            have : (c₀ + 1) * amBlockSize n k ≤ (idx / amBlockSize n k) * amBlockSize n k :=
              Nat.mul_le_mul_right _ (by omega)
            unfold amBlockSize at *; nlinarith
          have hcb : amOutIdx n k c₀ / amBlockSize n k = c₀ := by
            unfold amOutIdx
            rw [Nat.mul_comm c₀ (amBlockSize n k), Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt (by unfold amBlockSize; omega), Nat.add_zero]
          have hcm : amOutIdx n k c₀ % amBlockSize n k = k * (n + 1) := by
            unfold amOutIdx
            rw [Nat.mul_comm c₀ (amBlockSize n k), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by unfold amBlockSize; omega)]
          exact ⟨hlt, fun _ => Or.inr ⟨hreq, Or.inr ⟨by omega, hcm, hi, by rwa [hcb]⟩⟩,
            fun h => by omega, fun h => by omega⟩
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
          have hc₀lt := ht.1 (idx / amBlockSize n k) hi c₀ hc₀
          have hlt : amOutIdx n k c₀ < idx := by
            unfold amOutIdx
            have : (c₀ + 1) * amBlockSize n k ≤ (idx / amBlockSize n k) * amBlockSize n k :=
              Nat.mul_le_mul_right _ (by omega)
            unfold amBlockSize at *; nlinarith
          have hcb : amOutIdx n k c₀ / amBlockSize n k = c₀ := by
            unfold amOutIdx
            rw [Nat.mul_comm c₀ (amBlockSize n k), Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt (by unfold amBlockSize; omega), Nat.add_zero]
          have hcm : amOutIdx n k c₀ % amBlockSize n k = k * (n + 1) := by
            unfold amOutIdx
            rw [Nat.mul_comm c₀ (amBlockSize n k), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by unfold amBlockSize; omega)]
          exact ⟨hlt, fun _ => Or.inr ⟨hreq, Or.inr ⟨by omega, hcm, hi, by rwa [hcb]⟩⟩,
            fun h => by omega, fun h => by omega⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
          have hplt : p < k := List.mem_range.1 hp
          have hpk : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          have hlt : (idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + n < idx := by
            nlinarith
          have hltB : p * (n + 1) + n < amBlockSize n k := by unfold amBlockSize; nlinarith
          have hcb : ((idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + n) /
              amBlockSize n k = idx / amBlockSize n k := by
            rw [Nat.add_assoc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
              Nat.mul_add_div hBpos, Nat.div_eq_of_lt hltB, Nat.add_zero]
          have hcm : ((idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + n) %
              amBlockSize n k = p * (n + 1) + n := by
            rw [Nat.add_assoc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
              Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
          refine ⟨hlt, fun _ => Or.inr ⟨hreq, Or.inl ⟨hcb, by nlinarith, ?_⟩⟩,
            fun h => by omega, fun h => by omega⟩
          rw [hcm, Nat.mul_comm p (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        · simp at hc
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
          have hplt : p < k := List.mem_range.1 hp
          have hpk : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          have hlt : (idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + n < idx := by
            nlinarith
          have hltB : p * (n + 1) + n < amBlockSize n k := by unfold amBlockSize; nlinarith
          have hcb : ((idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + n) /
              amBlockSize n k = idx / amBlockSize n k := by
            rw [Nat.add_assoc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
              Nat.mul_add_div hBpos, Nat.div_eq_of_lt hltB, Nat.add_zero]
          have hcm : ((idx / amBlockSize n k) * amBlockSize n k + p * (n + 1) + n) %
              amBlockSize n k = p * (n + 1) + n := by
            rw [Nat.add_assoc, Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k),
              Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
          refine ⟨hlt, fun _ => Or.inr ⟨hreq, Or.inl ⟨hcb, by nlinarith, ?_⟩⟩,
            fun h => by omega, fun h => by omega⟩
          rw [hcm, Nat.mul_comm p (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        · simp at hc
    · by_cases h2 : idx < nnf.length * amBlockSize n k + 3 * (selPairs k n).length
      · set j := (idx - nnf.length * amBlockSize n k) / 3
        set r := (idx - nnf.length * amBlockSize n k) % 3
        have hj : j < (selPairs k n).length := by omega
        have hr : r < 3 := by omega
        have hidx_eq : idx = nnf.length * amBlockSize n k + 3 * j + r := by omega
        rw [nnfToAntiMono_getElem_sel n k nnf hidx hidx_eq hj hr] at hc
        dsimp only at hc
        split_ifs at hc with hr0 hr1
        · simp at hc
        · simp at hc
        · have hreq : r = 2 := by omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;>
            exact ⟨by omega, fun h => by omega,
              fun _ => ⟨hreq, by omega, by omega, by omega, by omega⟩, fun h => by omega⟩
      · have hidx_eq : idx = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at hidx; omega
        rw [nnfToAntiMono_getElem_root n k nnf hidx hidx_eq] at hc
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
        rcases hc with rfl | ⟨j, hj, rfl⟩
        · have hlt : amOutIdx n k (nnf.length - 1) < idx := by
            unfold amOutIdx
            have : (nnf.length - 1 + 1) * amBlockSize n k = nnf.length * amBlockSize n k := by
              rw [Nat.sub_add_cancel hnnf_pos]
            unfold amBlockSize at *; nlinarith
          exact ⟨hlt, fun h => by omega, fun h => by omega, fun _ => Or.inl rfl⟩
        · exact ⟨by omega, fun h => by omega, fun h => by omega,
            fun _ => Or.inr ⟨by omega, by omega, by omega⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx c hc
    exact (hEdge idx hidx c hc).1
  · intro c hc
    rw [fanOut_le_one_iff]
    intro j₁ j₂ h₁ h₂ hc₁ hc₂
    have e₁ := hEdge j₁ h₁ c hc₁
    have e₂ := hEdge j₂ h₂ c hc₂
    by_cases h1a : j₁ < nnf.length * amBlockSize n k <;>
    by_cases h2a : j₂ < nnf.length * amBlockSize n k
    · rcases e₁.2.1 h1a with ⟨hr1, hw1, hcb1, hcm1, hp1, hcw1⟩ | ⟨hr1, hcase1⟩ <;>
      rcases e₂.2.1 h2a with ⟨hr2, hw2, hcb2, hcm2, hp2, hcw2⟩ | ⟨hr2, hcase2⟩
      · have hdiv : j₁ / amBlockSize n k = j₂ / amBlockSize n k := by omega
        have hp : (j₁ % amBlockSize n k) / (n + 1) = (j₂ % amBlockSize n k) / (n + 1) := by omega
        have hmod : j₁ % amBlockSize n k = j₂ % amBlockSize n k := by
          rw [← Nat.div_add_mod (j₁ % amBlockSize n k) (n + 1),
            ← Nat.div_add_mod (j₂ % amBlockSize n k) (n + 1), hp, hw1, hw2]
        rw [← Nat.div_add_mod j₁ (amBlockSize n k), ← Nat.div_add_mod j₂ (amBlockSize n k),
          hdiv, hmod]
      · rcases hcase2 with ⟨_, _, hcw2⟩ | ⟨_, hcm2, _⟩ <;> omega
      · rcases hcase1 with ⟨_, _, hcw1⟩ | ⟨_, hcm1, _⟩ <;> omega
      · rcases hcase1 with ⟨hcb1, hcm1, _⟩ | ⟨_, hcm1, hi1, hmem1⟩ <;>
        rcases hcase2 with ⟨hcb2, hcm2, _⟩ | ⟨_, hcm2, hi2, hmem2⟩
        · have hdiv : j₁ / amBlockSize n k = j₂ / amBlockSize n k := by omega
          rw [← Nat.div_add_mod j₁ (amBlockSize n k), ← Nat.div_add_mod j₂ (amBlockSize n k),
            hdiv, hr1, hr2]
        · omega
        · omega
        · have hclt : c / amBlockSize n k < nnf.length := by omega
          have hdiv := (fanOut_le_one_iff nnf (c / amBlockSize n k)).1
            (ht.2.1 (c / amBlockSize n k) hclt)
            (j₁ / amBlockSize n k) (j₂ / amBlockSize n k) hi1 hi2 hmem1 hmem2
          rw [← Nat.div_add_mod j₁ (amBlockSize n k), ← Nat.div_add_mod j₂ (amBlockSize n k),
            hdiv, hr1, hr2]
    · by_cases h2b : j₂ < nnf.length * amBlockSize n k + 3 * (selPairs k n).length
      · have hcoff : c < nnf.length * amBlockSize n k := lt_trans e₁.1 h1a
        have := (e₂.2.2.1 ⟨by omega, h2b⟩).2.1; omega
      · have hj₂ : j₂ = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at h₂; omega
        rcases e₂.2.2.2 hj₂ with rfl | ⟨hge, _⟩
        · have hcm : amOutIdx n k (nnf.length - 1) % amBlockSize n k = k * (n + 1) := by
            unfold amOutIdx; rw [Nat.mul_comm _ (amBlockSize n k), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by unfold amBlockSize; omega)]
          have hcb : amOutIdx n k (nnf.length - 1) / amBlockSize n k = nnf.length - 1 := by
            unfold amOutIdx; rw [Nat.mul_comm _ (amBlockSize n k), Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt (by unfold amBlockSize; omega), Nat.add_zero]
          rcases e₁.2.1 h1a with
            ⟨_, _, _, hcm1, _⟩ | ⟨_, ⟨_, hcm1, _⟩ | ⟨hlt1, _, hi1, _⟩⟩ <;> omega
        · have hcoff : c < nnf.length * amBlockSize n k := lt_trans e₁.1 h1a; omega
    · by_cases h1b : j₁ < nnf.length * amBlockSize n k + 3 * (selPairs k n).length
      · have hcoff : c < nnf.length * amBlockSize n k := lt_trans e₂.1 h2a
        have := (e₁.2.2.1 ⟨by omega, h1b⟩).2.1; omega
      · have hj₁ : j₁ = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at h₁; omega
        rcases e₁.2.2.2 hj₁ with rfl | ⟨hge, _⟩
        · have hcm : amOutIdx n k (nnf.length - 1) % amBlockSize n k = k * (n + 1) := by
            unfold amOutIdx; rw [Nat.mul_comm _ (amBlockSize n k), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by unfold amBlockSize; omega)]
          have hcb : amOutIdx n k (nnf.length - 1) / amBlockSize n k = nnf.length - 1 := by
            unfold amOutIdx; rw [Nat.mul_comm _ (amBlockSize n k), Nat.mul_add_div hBpos,
              Nat.div_eq_of_lt (by unfold amBlockSize; omega), Nat.add_zero]
          rcases e₂.2.1 h2a with
            ⟨_, _, _, hcm2, _⟩ | ⟨_, ⟨_, hcm2, _⟩ | ⟨hlt2, _, hi2, _⟩⟩ <;> omega
        · have hcoff : c < nnf.length * amBlockSize n k := lt_trans e₂.1 h2a; omega
    · have hOutLt : amOutIdx n k (nnf.length - 1) < nnf.length * amBlockSize n k := by
        unfold amOutIdx
        have h1 : (nnf.length - 1 + 1) * amBlockSize n k = nnf.length * amBlockSize n k := by
          rw [Nat.sub_add_cancel hnnf_pos]
        have h2 : k * (n + 1) < amBlockSize n k := by unfold amBlockSize; omega
        rw [Nat.add_mul, one_mul] at h1; omega
      by_cases h1b : j₁ < nnf.length * amBlockSize n k + 3 * (selPairs k n).length <;>
      by_cases h2b : j₂ < nnf.length * amBlockSize n k + 3 * (selPairs k n).length
      · have a₁ := e₁.2.2.1 ⟨by omega, h1b⟩
        have a₂ := e₂.2.2.1 ⟨by omega, h2b⟩
        omega
      · have a₁ := e₁.2.2.1 ⟨by omega, h1b⟩
        have hj₂ : j₂ = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at h₂; omega
        rcases e₂.2.2.2 hj₂ with rfl | ⟨_, _, hmod⟩ <;> omega
      · have a₂ := e₂.2.2.1 ⟨by omega, h2b⟩
        have hj₁ : j₁ = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at h₁; omega
        rcases e₁.2.2.2 hj₁ with rfl | ⟨_, _, hmod⟩ <;> omega
      · have hj₁ : j₁ = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at h₁; omega
        have hj₂ : j₂ = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at h₂; omega
        omega
  · intro idx hidx
    clear hEdge
    by_cases h1 : idx < nnf.length * amBlockSize n k
    · have hi : idx / amBlockSize n k < nnf.length :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr : idx % amBlockSize n k < amBlockSize n k := Nat.mod_lt _ hBpos
      have hidx_eq : idx = (idx / amBlockSize n k) * amBlockSize n k + idx % amBlockSize n k := by
        rw [Nat.mul_comm (idx / amBlockSize n k) (amBlockSize n k)]
        exact (Nat.div_add_mod idx (amBlockSize n k)).symm
      rw [nnfToAntiMono_getElem_body n k nnf hidx hidx_eq hi hr]
      by_cases hsub : idx % amBlockSize n k < k * (n + 1)
      · set p := (idx % amBlockSize n k) / (n + 1)
        set w := (idx % amBlockSize n k) % (n + 1)
        have hp : p < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hw : w ≤ n := by
          have : (idx % amBlockSize n k) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
          omega
        have hpk : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        have hr_eq : idx % amBlockSize n k = p * (n + 1) + w := by
          rw [Nat.mul_comm p (n + 1)]
          exact (Nat.div_add_mod (idx % amBlockSize n k) (n + 1)).symm
        have hsub_nd : (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              idx % amBlockSize n k]'(by rw [amNodeBlock_length]; exact hr) =
            (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              p * (n + 1) + w]'(by rw [amNodeBlock_length]; unfold amBlockSize; nlinarith) := by
          simp only [hr_eq]
        rw [hsub_nd, amNodeBlock_getElem_sub n k (idx / amBlockSize n k) _ hp hw]
        dsimp only
        split_ifs
        · exact List.nodup_nil
        · exact List.nodup_nil
        · exact List.nodup_nil
        · exact List.nodup_nil
        · exact List.nodup_singleton _
        · exact (List.nodup_range.filter _).map (fun _ _ h => by omega)
        · exact List.nodup_nil
      · have hreq : idx % amBlockSize n k = k * (n + 1) := by
          have hBdef : amBlockSize n k = k * (n + 1) + 1 := rfl
          omega
        have hout_nd : (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              idx % amBlockSize n k]'(by rw [amNodeBlock_length]; exact hr) =
            (amNodeBlock n k (idx / amBlockSize n k) nnf[idx / amBlockSize n k])[
              k * (n + 1)]'(by rw [amNodeBlock_length]; unfold amBlockSize; omega) := by
          simp only [hreq]
        rw [hout_nd, amNodeBlock_getElem_out]
        split_ifs
        · exact (ht.2.2 (idx / amBlockSize n k) hi).map (fun a b h => by
            unfold amOutIdx at h; exact Nat.eq_of_mul_eq_mul_right hBpos (by omega))
        · exact (ht.2.2 (idx / amBlockSize n k) hi).map (fun a b h => by
            unfold amOutIdx at h; exact Nat.eq_of_mul_eq_mul_right hBpos (by omega))
        · exact List.nodup_range.map (fun a b h =>
            Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by omega))
        · exact List.nodup_nil
        · exact List.nodup_range.map (fun a b h =>
            Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by omega))
        · exact List.nodup_nil
    · by_cases h2 : idx < nnf.length * amBlockSize n k + 3 * (selPairs k n).length
      · set j := (idx - nnf.length * amBlockSize n k) / 3
        set r := (idx - nnf.length * amBlockSize n k) % 3
        have hj : j < (selPairs k n).length := by omega
        have hr : r < 3 := by omega
        have hidx_eq : idx = nnf.length * amBlockSize n k + 3 * j + r := by omega
        rw [nnfToAntiMono_getElem_sel n k nnf hidx hidx_eq hj hr]
        dsimp only; split_ifs
        · exact List.nodup_nil
        · exact List.nodup_nil
        · simp
      · have hidx_eq : idx = nnf.length * amBlockSize n k + 3 * (selPairs k n).length := by
          rw [nnfToAntiMono_length] at hidx; omega
        rw [nnfToAntiMono_getElem_root n k nnf hidx hidx_eq]
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_range.map (fun a b h => by omega)⟩
        intro hmem
        obtain ⟨j, _, heq⟩ := List.mem_map.1 hmem
        unfold amOutIdx at heq
        have h1 : (nnf.length - 1 + 1) * amBlockSize n k = nnf.length * amBlockSize n k := by
          rw [Nat.sub_add_cancel hnnf_pos]
        have h2 : k * (n + 1) < amBlockSize n k := by unfold amBlockSize; omega
        rw [Nat.add_mul, one_mul] at h1; omega

/-! ### Correctness of selector and `nnfToAntiMono` -/

theorem mem_selPairs {k n : ℕ} {p₁ u₁ p₂ u₂ : ℕ} :
    ((p₁, u₁), (p₂, u₂)) ∈ selPairs k n ↔
      p₁ < k ∧ u₁ < n ∧ p₂ < k ∧ u₂ < n ∧
        ((p₁ = p₂ ∧ u₁ < u₂) ∨ (p₁ < p₂ ∧ u₂ ≤ u₁)) := by
  simp only [selPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, ⟨hd, hcond⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨ha, hb, hc, hd, hcond⟩
  · rintro ⟨h1, h2, h3, h4, hcond⟩
    exact ⟨p₁, h1, u₁, h2, p₂, h3, u₂, ⟨h4, hcond⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Decode a weight-`k` assignment on `k * n` variables satisfying `selPairs k n` into a strictly
increasing `k`-tuple `u : ℕ → ℕ` in `{0, …, n - 1}`. -/
theorem decode_selPairs {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (y : Cslib.BitString (k * n)) (hwt : Cslib.BitString.weight y = k)
    (hsel : ∀ pr ∈ selPairs k n,
      !(bitAssign y (pr.1.1 * n + pr.1.2)) || !(bitAssign y (pr.2.1 * n + pr.2.2)) = true) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio k) ∧ (∀ p < k, u p < n) ∧
      ∀ p < k, ∀ w < n, bitAssign y (p * n + w) = decide (w = u p) := by
  have hn : 0 < n := by omega
  have hrow_uniq : ∀ p < k, ∀ u₁ u₂, u₁ < n → u₂ < n →
      bitAssign y (p * n + u₁) = true → bitAssign y (p * n + u₂) = true → u₁ = u₂ := by
    intro p hp u₁ u₂ hu₁ hu₂ hy₁ hy₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcl := hsel ((p, u₁), (p, u₂)) (mem_selPairs.2 ⟨hp, hu₁, hp, hu₂, Or.inl ⟨rfl, hlt⟩⟩)
      rw [hy₁, hy₂] at hcl; exact Bool.noConfusion hcl
    · have hcl := hsel ((p, u₂), (p, u₁)) (mem_selPairs.2 ⟨hp, hu₂, hp, hu₁, Or.inl ⟨rfl, hlt⟩⟩)
      rw [hy₁, hy₂] at hcl; exact Bool.noConfusion hcl
  let T : Finset (Fin (k * n)) := Finset.univ.filter fun v => y v = true
  have hTcard : T.card = k := by simpa [T, Cslib.BitString.weight] using hwt
  let rowOf : Fin (k * n) → Fin k := fun v =>
    ⟨v.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ v.isLt)⟩
  have hinj : Set.InjOn rowOf T := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hy₁ : y v₁ = true := (Finset.mem_filter.1 hv₁).2
    have hy₂ : y v₂ = true := (Finset.mem_filter.1 hv₂).2
    have hd : v₁.val / n = v₂.val / n := congrArg Fin.val heq
    have hp : v₁.val / n < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ v₁.isLt)
    have hr1 : v₁.val % n < n := Nat.mod_lt _ hn
    have hr2 : v₂.val % n < n := Nat.mod_lt _ hn
    have hb1 : bitAssign y ((v₁.val / n) * n + v₁.val % n) = true := by
      have he : (v₁.val / n) * n + v₁.val % n = v₁.val := by
        have := Nat.div_add_mod v₁.val n; nlinarith
      simp [bitAssign_eq, he, v₁.isLt, hy₁]
    have hb2 : bitAssign y ((v₁.val / n) * n + v₂.val % n) = true := by
      have he : (v₁.val / n) * n + v₂.val % n = v₂.val := by
        rw [hd]; have := Nat.div_add_mod v₂.val n; nlinarith
      simp [bitAssign_eq, he, v₂.isLt, hy₂]
    have hrm := hrow_uniq _ hp _ _ hr1 hr2 hb1 hb2
    exact Fin.ext (by
      have := Nat.div_add_mod v₁.val n; have := Nat.div_add_mod v₂.val n; nlinarith)
  have himg : T.image rowOf = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hTcard, Fintype.card_fin])
  have hhas : ∀ p < k, ∃ w < n, bitAssign y (p * n + w) = true := by
    intro p hp
    have hmem : (⟨p, hp⟩ : Fin k) ∈ T.image rowOf := by rw [himg]; exact Finset.mem_univ _
    obtain ⟨v, hvT, hrv⟩ := Finset.mem_image.1 hmem
    have hd : v.val / n = p := congrArg Fin.val hrv
    refine ⟨v.val % n, Nat.mod_lt _ hn, ?_⟩
    have he : p * n + v.val % n = v.val := by
      rw [← hd]; have := Nat.div_add_mod v.val n; nlinarith
    simp [bitAssign_eq, he, v.isLt, (Finset.mem_filter.1 hvT).2]
  classical
  choose u hu_lt hu_true using hhas
  refine ⟨fun p => if hp : p < k then u p hp else 0, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hlt
    simp only [Set.mem_Iio] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte]
    by_contra hge
    have hle : u p₂ hp₂ ≤ u p₁ hp₁ := Nat.le_of_not_lt hge
    have hcl := hsel ((p₁, u p₁ hp₁), (p₂, u p₂ hp₂))
      (mem_selPairs.2 ⟨hp₁, hu_lt p₁ hp₁, hp₂, hu_lt p₂ hp₂, Or.inr ⟨hlt, hle⟩⟩)
    rw [hu_true p₁ hp₁, hu_true p₂ hp₂] at hcl
    exact Bool.noConfusion hcl
  · intro p hp; simp [hp, hu_lt p hp]
  · intro p hp w hw
    simp only [hp, ↓reduceDIte]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro hby; exact hrow_uniq p hp w (u p hp) hw (hu_lt p hp) hby (hu_true p hp)
    · rintro rfl; exact hu_true p hp

private theorem eval_selClause {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {nnf : List FormulaNode} (hne : nnf ≠ []) (ht : IsFormulaTree nnf)
    (y : Cslib.BitString (k * n)) {j : ℕ} (hj : j < (selPairs k n).length) :
    (evalFormulaNodes (nnfToAntiMono n k nnf) (bitAssign y)).getD
        (nnf.length * amBlockSize n k + 3 * j + 2) false =
      (!(bitAssign y ((selPairs k n)[j].1.1 * n + (selPairs k n)[j].1.2)) ||
       !(bitAssign y ((selPairs k n)[j].2.1 * n + (selPairs k n)[j].2.2))) := by
  have htAM := nnfToAntiMono_isFormulaTree hk hkn hne ht
  have hlt2 : nnf.length * amBlockSize n k + 3 * j + 2 < (nnfToAntiMono n k nnf).length := by
    rw [nnfToAntiMono_length]; omega
  rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hlt2,
    nnfToAntiMono_getElem_sel n k nnf hlt2 rfl hj (by omega)]
  dsimp only
  simp only [show ¬(2 = 0) by omega, show ¬(2 = 1) by omega, ↓reduceIte,
    show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, List.any_cons,
    List.any_nil, Bool.or_false]
  have hlt0 : nnf.length * amBlockSize n k + 3 * j < (nnfToAntiMono n k nnf).length := by omega
  have hlt1 : nnf.length * amBlockSize n k + 3 * j + 1 < (nnfToAntiMono n k nnf).length := by omega
  rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hlt0,
    evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hlt1]
  rw [nnfToAntiMono_getElem_sel n k nnf hlt0 (by omega) hj (r := 0) (by omega),
    nnfToAntiMono_getElem_sel n k nnf hlt1 rfl hj (r := 1) (by omega)]
  dsimp only
  simp only [↓reduceIte, show ¬(1 = 0) by omega]
  set m₁ := (selPairs k n)[j].1.1 * n + (selPairs k n)[j].1.2
  set m₂ := (selPairs k n)[j].2.1 * n + (selPairs k n)[j].2.2
  have hsimp : ∀ m : ℕ, (3 + 2 * m == 0) = false ∧ (3 + 2 * m == 1) = false ∧
      (3 + 2 * m == 2) = false ∧ ((3 + 2 * m - 3) % 2 == 0) = true ∧ (3 + 2 * m - 3) / 2 = m :=
    fun m => ⟨by rw [beq_eq_false_iff_ne]; omega, by rw [beq_eq_false_iff_ne]; omega,
      by rw [beq_eq_false_iff_ne]; omega, by rw [beq_iff_eq]; omega, by omega⟩
  obtain ⟨a0, a1, a2, ap, ad⟩ := hsimp m₁
  obtain ⟨b0, b1, b2, bp, bd⟩ := hsimp m₂
  simp only [a0, a1, a2, ap, ad, b0, b1, b2, bp, bd, Bool.false_eq_true, ↓reduceIte]

/-- Evaluation of `nnfToAntiMono` under an assignment `y` whose rows pick a strictly increasing
tuple `u_0 < ⋯ < u_{k-1} < n`. -/
theorem evalFormulaTree_nnfToAntiMono {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {nnf : List FormulaNode} (hne : nnf ≠ []) (ht : IsFormulaTree nnf) (hnnf : IsNNF nnf)
    (y : Cslib.BitString (k * n))
    (u : ℕ → ℕ) (hu_lt : ∀ p < k, u p < n)
    (hy_eq : ∀ p < k, ∀ w < n, bitAssign y (p * n + w) = decide (w = u p))
    (hsel : ∀ pr ∈ selPairs k n,
      !(bitAssign y (pr.1.1 * n + pr.1.2)) || !(bitAssign y (pr.2.1 * n + pr.2.2)) = true) :
    evalFormulaTree (nnfToAntiMono n k nnf) (bitAssign y) =
      evalFormulaTree nnf (fun v => decide (∃ p < k, u p = v)) := by
  have htAM := nnfToAntiMono_isFormulaTree hk hkn hne ht
  set α := fun v => decide (∃ p < k, u p = v)
  have hOut : ∀ i (hi : i < nnf.length),
      (evalFormulaNodes (nnfToAntiMono n k nnf) (bitAssign y)).getD (amOutIdx n k i) false =
        (evalFormulaNodes nnf α).getD i false := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hlt_out : amOutIdx n k i < (nnfToAntiMono n k nnf).length := by
        rw [nnfToAntiMono_length]; unfold amOutIdx
        have : (i + 1) * amBlockSize n k ≤ nnf.length * amBlockSize n k :=
          Nat.mul_le_mul_right _ (by omega)
        unfold amBlockSize at *; nlinarith
      rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hlt_out,
        evalFormulaNodes_getD_topo ht.1 α hi]
      rw [nnfToAntiMono_getElem_body n k nnf hlt_out (r := k * (n + 1)) rfl hi
        (by unfold amBlockSize; omega), amNodeBlock_getElem_out]
      have hne2 : (nnf[i].1 == 2) = false := beq_false_of_ne (hnnf _ (List.getElem_mem hi))
      by_cases h0 : (nnf[i].1 == 0) = true
      · simp only [h0, beq_self_eq_true, ↓reduceIte, List.all_map]
        rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, Function.comp_apply]
        refine forall_congr' fun c => imp_congr_right fun hc => ?_
        have hclt := ht.1 i hi c hc
        rw [ih c hclt (by omega)]
      · by_cases h1 : (nnf[i].1 == 1) = true
        · simp only [h0, h1, show (1 == 0) = false from rfl, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, List.any_map]
          rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Function.comp_apply]
          refine exists_congr fun c => and_congr_right fun hc => ?_
          have hclt := ht.1 i hi c hc
          rw [ih c hclt (by omega)]
        · have hge3 : ¬ nnf[i].1 < 3 := by
            have hn0 : nnf[i].1 ≠ 0 := fun h => h0 (by simp [h])
            have hn1 : nnf[i].1 ≠ 1 := fun h => h1 (by simp [h])
            have hn2 : nnf[i].1 ≠ 2 := hnnf _ (List.getElem_mem hi)
            omega
          set v := (nnf[i].1 - 3) / 2
          by_cases hpar : ((nnf[i].1 - 3) % 2 == 0) = true
          · simp only [h0, h1, hne2, hpar, Bool.false_eq_true, ↓reduceIte]
            by_cases hvn : v < n
            · simp only [hvn, decide_true, ↓reduceIte, beq_self_eq_true, List.all_map]
              rw [Bool.eq_iff_iff]
              simp only [List.all_eq_true, List.mem_range, Function.comp_apply,
                Bool.not_eq_true', α, decide_eq_false_iff_not, not_exists, not_and]
              refine forall_congr' fun p => imp_congr_right fun hp => ?_
              have hagg_lt : i * amBlockSize n k + p * (n + 1) + n <
                  (nnfToAntiMono n k nnf).length := by
                rw [nnfToAntiMono_length]
                have h1' : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                have h2' : (i + 1) * amBlockSize n k ≤ nnf.length * amBlockSize n k :=
                  Nat.mul_le_mul_right _ (by omega)
                unfold amBlockSize at *; nlinarith
              rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hagg_lt]
              have hagg_nd :
                  (nnfToAntiMono n k nnf)[i * amBlockSize n k + p * (n + 1) + n]'hagg_lt =
                  (0, [i * amBlockSize n k + p * (n + 1)]) := by
                rw [nnfToAntiMono_getElem_body n k nnf hagg_lt (r := p * (n + 1) + n) (by omega) hi
                  (by
                    have : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                    unfold amBlockSize; nlinarith),
                  amNodeBlock_getElem_sub n k i nnf[i] hp (le_refl n)]
                simp [hge3, hpar, hvn, v]
              rw [hagg_nd]
              simp only [beq_self_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
              have hlf_lt : i * amBlockSize n k + p * (n + 1) <
                  (nnfToAntiMono n k nnf).length := by omega
              rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hlf_lt]
              have hlf_nd : (nnfToAntiMono n k nnf)[i * amBlockSize n k + p * (n + 1)]'hlf_lt =
                  (3 + 2 * (p * n + v), []) := by
                rw [nnfToAntiMono_getElem_body n k nnf hlf_lt (r := p * (n + 1) + 0) (by omega) hi
                  (by
                    have : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                    unfold amBlockSize; nlinarith),
                  amNodeBlock_getElem_sub n k i nnf[i] hp (Nat.zero_le n)]
                have hn0 : 0 < n := by omega
                simp [hn0, hge3, hpar, hvn, v]
              rw [hlf_nd]
              have hc0 : (3 + 2 * (p * n + v) == 0) = false := by
                rw [beq_eq_false_iff_ne]; omega
              have hc1 : (3 + 2 * (p * n + v) == 1) = false := by
                rw [beq_eq_false_iff_ne]; omega
              have hc2 : (3 + 2 * (p * n + v) == 2) = false := by
                rw [beq_eq_false_iff_ne]; omega
              have hcp : ((3 + 2 * (p * n + v) - 3) % 2 == 0) = true := by
                rw [beq_iff_eq]; omega
              have hcd : (3 + 2 * (p * n + v) - 3) / 2 = p * n + v := by omega
              simp only [hc0, hc1, hc2, hcp, hcd, Bool.false_eq_true, ↓reduceIte,
                hy_eq p hp v hvn]
              by_cases huv : u p = v
              · simp [huv]
              · simp [huv, Ne.symm huv]
            · simp only [hvn, decide_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                List.all_nil, α]
              have hno : ¬ ∃ p < k, u p = v := by
                rintro ⟨p, hp, hup⟩; exact hvn (hup ▸ hu_lt p hp)
              simp [hno]
          · simp only [h0, h1, hne2, hpar, Bool.false_eq_true, ↓reduceIte]
            by_cases hvn : v < n
            · simp only [hvn, decide_true, ↓reduceIte, show (1 == 0) = false from rfl,
                Bool.false_eq_true, beq_self_eq_true, List.any_map]
              rw [Bool.eq_iff_iff]
              simp only [List.any_eq_true, List.mem_range, Function.comp_apply,
                α, decide_eq_true_eq]
              refine exists_congr fun p => and_congr_right fun hp => ?_
              have hagg_lt : i * amBlockSize n k + p * (n + 1) + n <
                  (nnfToAntiMono n k nnf).length := by
                rw [nnfToAntiMono_length]
                have h1' : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                have h2' : (i + 1) * amBlockSize n k ≤ nnf.length * amBlockSize n k :=
                  Nat.mul_le_mul_right _ (by omega)
                unfold amBlockSize at *; nlinarith
              rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hagg_lt]
              have hagg_nd :
                  (nnfToAntiMono n k nnf)[i * amBlockSize n k + p * (n + 1) + n]'hagg_lt =
                  (0, ((List.range n).filter (· != v)).map
                    (i * amBlockSize n k + p * (n + 1) + ·)) := by
                rw [nnfToAntiMono_getElem_body n k nnf hagg_lt (r := p * (n + 1) + n) (by omega) hi
                  (by
                    have : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                    unfold amBlockSize; nlinarith),
                  amNodeBlock_getElem_sub n k i nnf[i] hp (le_refl n)]
                simp [hge3, hpar, hvn, v]
              rw [hagg_nd]
              simp only [beq_self_eq_true, ↓reduceIte, List.all_map, List.all_eq_true,
                List.mem_filter, List.mem_range, bne_iff_ne, Function.comp_apply]
              have hstep : ∀ w < n,
                  (evalFormulaNodes (nnfToAntiMono n k nnf) (bitAssign y)).getD
                    (i * amBlockSize n k + p * (n + 1) + w) false = !decide (w = u p) := by
                intro w hw
                have hlf_lt : i * amBlockSize n k + p * (n + 1) + w <
                    (nnfToAntiMono n k nnf).length := by omega
                rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hlf_lt]
                have hlf_nd : (nnfToAntiMono n k nnf)[
                      i * amBlockSize n k + p * (n + 1) + w]'hlf_lt =
                    (3 + 2 * (p * n + w), []) := by
                  rw [nnfToAntiMono_getElem_body n k nnf hlf_lt (r := p * (n + 1) + w) (by omega) hi
                    (by
                      have : (p + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ (by omega)
                      unfold amBlockSize; nlinarith),
                    amNodeBlock_getElem_sub n k i nnf[i] hp hw.le]
                  simp [hw, hge3, hpar, hvn, v]
                rw [hlf_nd]
                have hc0 : (3 + 2 * (p * n + w) == 0) = false := by
                  rw [beq_eq_false_iff_ne]; omega
                have hc1 : (3 + 2 * (p * n + w) == 1) = false := by
                  rw [beq_eq_false_iff_ne]; omega
                have hc2 : (3 + 2 * (p * n + w) == 2) = false := by
                  rw [beq_eq_false_iff_ne]; omega
                have hcp : ((3 + 2 * (p * n + w) - 3) % 2 == 0) = true := by
                  rw [beq_iff_eq]; omega
                have hcd : (3 + 2 * (p * n + w) - 3) / 2 = p * n + w := by omega
                simp only [hc0, hc1, hc2, hcp, hcd, Bool.false_eq_true, ↓reduceIte,
                  hy_eq p hp w hw]
              constructor
              · intro hall
                by_contra hne_u
                have hval := hall (u p) ⟨hu_lt p hp, hne_u⟩
                rw [hstep (u p) (hu_lt p hp)] at hval
                simp at hval
              · intro hup w ⟨hw, hne_w⟩
                rw [hstep w hw]; simp [hup, hne_w]
            · simp only [hvn, decide_false, Bool.false_eq_true, ↓reduceIte,
                show (1 == 0) = false from rfl, beq_self_eq_true, List.any_nil, α]
              have hno : ¬ ∃ p < k, u p = v := by
                rintro ⟨p, hp, hup⟩; exact hvn (hup ▸ hu_lt p hp)
              simp [hno]
  have hroot_ne : (nnfToAntiMono n k nnf).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro h; have := congrArg List.length h; rw [nnfToAntiMono_length, List.length_nil] at this
    omega
  have hnnf_ne : nnf.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
  simp only [evalFormulaTree_eq, hroot_ne, hnnf_ne, Bool.false_eq_true, ↓reduceIte,
    nnfToAntiMono_length, Nat.add_sub_cancel]
  have hroot_lt : nnf.length * amBlockSize n k + 3 * (selPairs k n).length <
      (nnfToAntiMono n k nnf).length := by rw [nnfToAntiMono_length]; omega
  rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hroot_lt,
    nnfToAntiMono_getElem_root n k nnf hroot_lt rfl]
  simp only [beq_self_eq_true, ↓reduceIte, List.all_cons, List.all_map]
  have hall_sel : ((List.range (selPairs k n).length).all
      ((fun c => (evalFormulaNodes (nnfToAntiMono n k nnf) (bitAssign y)).getD c false) ∘
        fun j => nnf.length * amBlockSize n k + 3 * j + 2)) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hjlt := List.mem_range.1 hj
    dsimp only [Function.comp_apply]
    rw [eval_selClause hk hkn hne ht y hjlt]
    exact hsel _ (List.getElem_mem hjlt)
  rw [hall_sel, Bool.and_true]
  exact hOut (nnf.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)

/-- Soundness of selector clauses on the root of `nnfToAntiMono`. -/
theorem selPairs_of_evalFormulaTree_nnfToAntiMono {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {nnf : List FormulaNode} (hne : nnf ≠ []) (ht : IsFormulaTree nnf)
    (y : Cslib.BitString (k * n))
    (hev : evalFormulaTree (nnfToAntiMono n k nnf) (bitAssign y) = true) :
    ∀ pr ∈ selPairs k n,
      !(bitAssign y (pr.1.1 * n + pr.1.2)) || !(bitAssign y (pr.2.1 * n + pr.2.2)) = true := by
  have htAM := nnfToAntiMono_isFormulaTree hk hkn hne ht
  have hroot_ne : (nnfToAntiMono n k nnf).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro h; have := congrArg List.length h; rw [nnfToAntiMono_length, List.length_nil] at this
    omega
  simp only [evalFormulaTree_eq, hroot_ne, Bool.false_eq_true, ↓reduceIte,
    nnfToAntiMono_length, Nat.add_sub_cancel] at hev
  have hroot_lt : nnf.length * amBlockSize n k + 3 * (selPairs k n).length <
      (nnfToAntiMono n k nnf).length := by rw [nnfToAntiMono_length]; omega
  rw [evalFormulaNodes_getD_topo htAM.1 (bitAssign y) hroot_lt,
    nnfToAntiMono_getElem_root n k nnf hroot_lt rfl] at hev
  simp only [beq_self_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true, List.all_map,
    List.all_eq_true, List.mem_range, Function.comp_apply] at hev
  intro pr hpr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpr
  have hcl := hev.2 j hj
  rwa [eval_selClause hk hkn hne ht y hj] at hcl

end

end Papers.arxiv_2208_12543
