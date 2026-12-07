module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.WitnessFourNode

/-!
# Five-Node Relay Witness for Lemma 4 / Eq. (75) Standing-Hypothesis Verification

This module constructs a $5$-node discrete memoryless relay network `(fiveIndJointPMF, fiveIndRhat)`
with source `0`, relays `relayNodes 5 = {1, 2, 3}`, destination `4`, input alphabets
$X_0 \in \mathrm{Fin}\, 4$, $X_1 = (A, B) \in \mathrm{Fin}\, 4 \times \mathrm{Fin}\, 2$,
$X_2 \in \mathrm{Fin}\, 8$, $X_3 \in \mathrm{Fin}\, 16$, deterministic channel
$Y_1 = \hat{Y}_1 = X_0$, $Y_2 = \hat{Y}_2 = B$, $Y_3 = \hat{Y}_3 = X_2$, $Y_4 = (A, X_3)$, and
compression rate vector $\hat{\mathbf{R}} = (5 / 2, 3 / 2, 7 / 2)$.

We verify all standing hypotheses of Section VI and Lemma 4:
- `fiveInd_covering`: $\forall i,\, I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i$,
- `fiveInd_mem_compositeRateRegion`: $\hat{\mathbf{R}} \in \hat{\mathcal{R}}(\mathbf{L}^*)$,
- `fiveInd_isMaximalViolating_L0`: $U = \{1, 2\}$ is the maximal violating set of
  $\mathbf{L}_0 = \mathrm{singleLayering}\ 5$.

## Main declarations

- `Papers.arxiv_2209_10017.fiveIndJointPMF`, `Papers.arxiv_2209_10017.fiveIndRhat`
- `Papers.arxiv_2209_10017.fiveInd_covering`,
  `Papers.arxiv_2209_10017.fiveInd_mem_compositeRateRegion`,
  `Papers.arxiv_2209_10017.fiveInd_isMaximalViolating_L0`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section FiveNodeCarrier

/-- Proof that `3 ≤ 5` for the $5$-node Eq. (75) counterexample network. -/
abbrev fiveIndHd : 3 ≤ 5 := by omega

/-- Relay set of the $5$-node network equals `{1, 2, 3}`. -/
lemma relayNodes_fiveInd_eq : relayNodes 5 = {(1 : Fin 5), 2, 3} := by
  ext i; fin_cases i <;> simp

/-- Input alphabets for the $5$-node network: `Fin 4`, `Fin 8`, `Fin 8`, `Fin 16`, and `Fin 1`. -/
abbrev fiveIndWX (i : Fin 5) : Type :=
  Fin (if i.val = 0 then 4 else if i.val = 1 then 8 else if i.val = 2 then 8
    else if i.val = 3 then 16 else 1)

/-- Output alphabets for the $5$-node network: `Fin 1`, `Fin 4`, `Fin 2`, `Fin 8`, and `Fin 64`. -/
abbrev fiveIndWY (i : Fin 5) : Type :=
  Fin (if i.val = 1 then 4 else if i.val = 2 then 2 else if i.val = 3 then 8
    else if i.val = 4 then 64 else 1)

/-- Relay compression alphabets for the $5$-node network: `Fin 4`, `Fin 2`, `Fin 8` at relays
`1, 2, 3`. -/
abbrev fiveIndWYhat (i : Fin 5) : Type :=
  Fin (if i.val = 1 then 4 else if i.val = 2 then 2 else if i.val = 3 then 8 else 1)

/-- `Unique` instance on the destination input alphabet `fiveIndWX (destNode 5 fiveIndHd)`. -/
@[instance_reducible]
def instUniqueFiveIndWXDest : Unique (fiveIndWX (destNode 5 fiveIndHd)) where
  default := 0
  uniq x := by
    apply Fin.ext
    have hx : x.val < 1 :=
      lt_of_lt_of_eq x.isLt (by rw [destNode_val 5 fiveIndHd]; norm_num)
    rw [Fin.val_zero]; omega

/-- Relay `1` in `relayNodes 5`. -/
abbrev fiveIndR1 : relayNodes 5 := ⟨1, by simp [mem_relayNodes_iff]⟩

/-- Relay `2` in `relayNodes 5`. -/
abbrev fiveIndR2 : relayNodes 5 := ⟨2, by simp [mem_relayNodes_iff]⟩

/-- Relay `3` in `relayNodes 5`. -/
abbrev fiveIndR3 : relayNodes 5 := ⟨3, by simp [mem_relayNodes_iff]⟩

lemma fiveInd_relay_cases (i : relayNodes 5) :
    i = fiveIndR1 ∨ i = fiveIndR2 ∨ i = fiveIndR3 := by
  have hi : i.1 ∈ ({(1 : Fin 5), 2, 3} : Finset (Fin 5)) := relayNodes_fiveInd_eq ▸ i.2
  rcases Finset.mem_insert.mp hi with h1 | h23
  · exact Or.inl (Subtype.ext h1)
  · rcases Finset.mem_insert.mp h23 with h2 | h3
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp h3)))

private lemma fiveInd_relaySub_cases {S : Finset (Fin 5)} (hS : S ⊆ relayNodes 5)
    (hSne : S.Nonempty) :
    S = {1} ∨ S = {2} ∨ S = {3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨
      S = relayNodes 5 := by
  have hmem : ∀ x ∈ S, x = (1 : Fin 5) ∨ x = 2 ∨ x = 3 := fun x hx ↦ by
    have h1 := relayNodes_fiveInd_eq ▸ hS hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h1
  by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S <;>
    by_cases h3 : (3 : Fin 5) ∈ S
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hS ?_))))))
    rw [relayNodes_fiveInd_eq]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx23
    · exact h1
    · rcases Finset.mem_insert.mp hx23 with rfl | hx3
      · exact h2
      · exact (Finset.mem_singleton.mp hx3) ▸ h3
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; specialize hmem x; aesop))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; specialize hmem x; aesop)))))
  · exact Or.inl (by ext x; specialize hmem x; aesop)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; specialize hmem x; aesop))))))
  · exact Or.inr (Or.inl (by ext x; specialize hmem x; aesop))
  · exact Or.inr (Or.inr (Or.inl (by ext x; specialize hmem x; aesop)))
  · obtain ⟨a, ha⟩ := hSne
    rcases hmem a ha with rfl | rfl | rfl <;> contradiction

private lemma fiveIndWY_size_eq (i : relayNodes 5) :
    (if i.1.val = 1 then 4 else if i.1.val = 2 then 2 else if i.1.val = 3 then 8
      else if i.1.val = 4 then 64 else 1) =
    (if i.1.val = 1 then 4 else if i.1.val = 2 then 2 else if i.1.val = 3 then 8 else 1) := by
  rcases fiveInd_relay_cases i with rfl | rfl | rfl <;> simp

/-- Uniform source distribution on `fiveIndWX (sourceNode 5 fiveIndHd)`. -/
def fiveIndPX1 : PMF (fiveIndWX (sourceNode 5 fiveIndHd)) := PMF.uniformFintype _

/-- Uniform relay input distributions on `fiveIndWX i.1` for `i : relayNodes 5`. -/
def fiveIndPX : ∀ i : relayNodes 5, PMF (fiveIndWX i.1) := fun _ ↦ PMF.uniformFintype _

/-- Lossless relay compression channel $\hat{Y}_i = Y_i$ on `relayNodes 5`. -/
def fiveIndPYhat :
    ∀ i : relayNodes 5, DiscreteChannel (fiveIndWX i.1 × fiveIndWY i.1) (fiveIndWYhat i.1) :=
  fun i xy ↦ PMF.pure (Fin.cast (fiveIndWY_size_eq i) xy.2)

/-- Deterministic $5$-node channel: $Y_1 = X_0$, $Y_2 = X_1 \bmod 2$, $Y_3 = X_2$,
$Y_4 = 16 \cdot \lfloor X_1 / 2 \rfloor + X_3$. -/
def fiveIndW : DiscreteChannel (∀ i : Fin 5, fiveIndWX i) (∀ i : Fin 5, fiveIndWY i) :=
  fun x ↦ PMF.pure fun i ↦
    if h1 : i.val = 1 then Fin.cast (by simp [h1]) (x 0)
    else if h2 : i.val = 2 then ⟨(x 1).val % 2, by simp [h2]; omega⟩
    else if h3 : i.val = 3 then Fin.cast (by simp [h3]) (x 2)
    else if h4 : i.val = 4 then
      ⟨((x 1).val / 2) * 16 + (x 3).val, by
        have h1lt : (x 1).val < 8 := (x 1).isLt
        have h3lt : (x 3).val < 16 := (x 3).isLt
        simp [h4]; omega⟩
    else 0

/-- Factored joint distribution of the $5$-node network. -/
def fiveIndJointPMF :
    PMF ((∀ i : Fin 5, fiveIndWX i) × (∀ i : Fin 5, fiveIndWY i) ×
      (∀ i : relayNodes 5, fiveIndWYhat i.1)) :=
  let _ := instUniqueFiveIndWXDest
  cfJointPMF fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat fiveIndW

/-- Positive compression rate vector `(5 / 2, 3 / 2, 7 / 2)` on `relayNodes 5`. -/
def fiveIndRhat : relayNodes 5 → ℝ :=
  fun i ↦ if i.1.val = 1 then 5 / 2 else if i.1.val = 2 then 3 / 2 else 7 / 2

lemma fiveIndJointPMF_support_eq :
    ∀ ω, fiveIndJointPMF ω ≠ 0 →
      (ω.2.1 1).val = (ω.1 0).val ∧
      (ω.2.1 2).val = (ω.1 1).val % 2 ∧
      (ω.2.1 3).val = (ω.1 2).val ∧
      (ω.2.1 4).val = ((ω.1 1).val / 2) * 16 + (ω.1 3).val ∧
      (ω.2.2 fiveIndR1).val = (ω.1 0).val ∧
      (ω.2.2 fiveIndR2).val = (ω.1 1).val % 2 ∧
      (ω.2.2 fiveIndR3).val = (ω.1 2).val := by
  let _ := instUniqueFiveIndWXDest
  rintro ⟨x, y, yhat⟩ hne
  change cfJointPMF fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat fiveIndW (x, y, yhat) ≠ 0 at hne
  rw [cfJointPMF_apply] at hne
  have hW : fiveIndW x y ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, zero_mul])
  have hy : y = fun i ↦
      if h1 : i.val = 1 then Fin.cast (by simp [h1]) (x 0)
      else if h2 : i.val = 2 then ⟨(x 1).val % 2, by simp [h2]; omega⟩
      else if h3 : i.val = 3 then Fin.cast (by simp [h3]) (x 2)
      else if h4 : i.val = 4 then
        ⟨((x 1).val / 2) * 16 + (x 3).val, by
          have h1lt : (x 1).val < 8 := (x 1).isLt
          have h3lt : (x 3).val < 16 := (x 3).isLt
          simp [h4]; omega⟩
      else 0 := by
    by_contra h'; exact hW (PMF.pure_apply_of_ne _ _ h')
  have hpY : ∀ i : relayNodes 5, fiveIndPYhat i (x i.1, y i.1) (yhat i) ≠ 0 := fun i hi0 ↦
    hne (by
      have hprod : (∏ j : relayNodes 5, fiveIndPYhat j (x j.1, y j.1) (yhat j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi0
      rw [hprod, mul_zero])
  have hyh1 : yhat fiveIndR1 = Fin.cast (fiveIndWY_size_eq fiveIndR1) (y 1) := by
    by_contra h'; exact hpY fiveIndR1 (PMF.pure_apply_of_ne _ _ h')
  have hyh2 : yhat fiveIndR2 = Fin.cast (fiveIndWY_size_eq fiveIndR2) (y 2) := by
    by_contra h'; exact hpY fiveIndR2 (PMF.pure_apply_of_ne _ _ h')
  have hyh3 : yhat fiveIndR3 = Fin.cast (fiveIndWY_size_eq fiveIndR3) (y 3) := by
    by_contra h'; exact hpY fiveIndR3 (PMF.pure_apply_of_ne _ _ h')
  have hy1v : (y 1).val = (x 0).val := by
    have h := congrArg (fun f ↦ (f 1).val) hy; simpa using h
  have hy2v : (y 2).val = (x 1).val % 2 := by
    have h := congrArg (fun f ↦ (f 2).val) hy; simpa using h
  have hy3v : (y 3).val = (x 2).val := by
    have h := congrArg (fun f ↦ (f 3).val) hy; simpa using h
  have hy4v : (y 4).val = ((x 1).val / 2) * 16 + (x 3).val := by
    have h := congrArg (fun f ↦ (f 4).val) hy; simpa using h
  have hyh1v : (yhat fiveIndR1).val = (x 0).val := by
    have hv := congrArg Fin.val hyh1; rw [Fin.val_cast] at hv; exact hv.trans hy1v
  have hyh2v : (yhat fiveIndR2).val = (x 1).val % 2 := by
    have hv := congrArg Fin.val hyh2; rw [Fin.val_cast] at hv; exact hv.trans hy2v
  have hyh3v : (yhat fiveIndR3).val = (x 2).val := by
    have hv := congrArg Fin.val hyh3; rw [Fin.val_cast] at hv; exact hv.trans hy3v
  exact ⟨hy1v, hy2v, hy3v, hy4v, hyh1v, hyh2v, hyh3v⟩

end FiveNodeCarrier

section FiveNodeEntropy

private lemma condEntropy_drop_snd {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Subsingleton α₂]
    (Q : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) :
    condEntropyRVBits Q (fun ω ↦ (U₁ ω, U₂ ω)) V = condEntropyRVBits Q U₁ V := by
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique α₂ := ⟨⟨U₂ ω₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : α₁ × α₂ ≃ α₁ :=
    { toFun := Prod.fst, invFun a := (a, default)
      left_inv p := Prod.ext rfl (Subsingleton.elim _ _), right_inv _ := rfl }
  exact condEntropyRVBits_equiv_left Q e (fun ω ↦ (U₁ ω, U₂ ω)) U₁ (fun _ ↦ rfl) V

private lemma condEntropy_drop_fst {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Subsingleton α₁]
    (Q : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) :
    condEntropyRVBits Q (fun ω ↦ (U₁ ω, U₂ ω)) V = condEntropyRVBits Q U₂ V := by
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique α₁ := ⟨⟨U₁ ω₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : α₁ × α₂ ≃ α₂ :=
    { toFun := Prod.snd, invFun a := (default, a)
      left_inv p := Prod.ext (Subsingleton.elim _ _) rfl, right_inv _ := rfl }
  exact condEntropyRVBits_equiv_left Q e (fun ω ↦ (U₁ ω, U₂ ω)) U₂ (fun _ ↦ rfl) V

private lemma subsingleton_xSub_of_empty {d : ℕ} {X : Fin d → Type*} {S : Finset (Fin d)}
    (hS : S = ∅) : Subsingleton (∀ i : ↥S, X i.1) :=
  ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hS] at i; exact Finset.notMem_empty _ i.2)⟩

private lemma subsingleton_yhatSub_of_empty {d : ℕ} {Yhat : Fin d → Type*} {S : Finset (Fin d)}
    (hS : S = ∅) : Subsingleton (∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) :=
  ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hS] at i; exact Finset.notMem_empty _ i.2)⟩

private lemma condEntropy_le_of_support_factor {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (Q : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (f : γ → β) (hsupp : ∀ ω, Q ω ≠ 0 → V ω = f (W ω)) :
    condEntropyRVBits Q U W ≤ condEntropyRVBits Q U V := by
  have h1 : condEntropyRVBits Q U W = condEntropyRVBits Q U (fun ω ↦ (W ω, V ω)) :=
    condEntropyRVBits_eq_of_support_bijection Q U W (fun ω ↦ (W ω, V ω))
      (fun w ↦ (w, f w)) Prod.fst fun ω hω ↦ ⟨Prod.ext rfl (hsupp ω hω).symm, rfl⟩
  rw [h1]
  exact condEntropyRVBits_prod_right_le Q U W V

private lemma condEntropy_le_logb_card_of_support_factor {Ω α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] (Q : PMF Ω) (U : Ω → α) (V : Ω → β) (K : Ω → κ)
    (f : κ × β → α) (hsupp : ∀ ω, Q ω ≠ 0 → U ω = f (K ω, V ω)) :
    condEntropyRVBits Q U V ≤ Real.logb 2 (Fintype.card κ) := by
  have hnn : 0 ≤ condEntropyRVBits Q K (fun ω ↦ (U ω, V ω)) :=
    condEntropyRVBits_nonneg Q K (fun ω ↦ (U ω, V ω))
  have hprod1 : condEntropyRVBits Q U V + condEntropyRVBits Q K (fun ω ↦ (U ω, V ω)) =
      condEntropyRVBits Q (fun ω ↦ (K ω, U ω)) V := by
    rw [condEntropyRVBits_prod_left]
  have hcomm : condEntropyRVBits Q (fun ω ↦ (K ω, U ω)) V =
      condEntropyRVBits Q (fun ω ↦ (U ω, K ω)) V :=
    condEntropyRVBits_equiv_left Q (Equiv.prodComm κ α) _ _ (fun _ ↦ rfl) V
  have hprod2 : condEntropyRVBits Q (fun ω ↦ (U ω, K ω)) V =
      condEntropyRVBits Q K V + condEntropyRVBits Q U (fun ω ↦ (K ω, V ω)) :=
    condEntropyRVBits_prod_left Q U K V
  have hz : condEntropyRVBits Q U (fun ω ↦ (K ω, V ω)) = 0 :=
    condEntropyRVBits_eq_zero_of_support_eq Q U (fun ω ↦ (K ω, V ω)) f hsupp
  have hle := (condEntropyRVBits_le_entropyRVBits Q K V).trans (entropyRVBits_le_logb_card Q K)
  linarith

private lemma logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private def fiveSplitA (x : fiveIndWX 1) : Fin 4 :=
  ⟨x.val / 2, by have h : x.val < 8 := lt_of_lt_of_eq x.isLt (by norm_num); omega⟩

private def fiveSplitB (x : fiveIndWX 1) : Fin 2 := ⟨x.val % 2, by omega⟩

private def fiveJoinAB (ab : Fin 4 × Fin 2) : fiveIndWX 1 :=
  ⟨ab.1.val * 2 + ab.2.val, by
    have h1 := ab.1.isLt; have h2 := ab.2.isLt
    exact Nat.lt_of_lt_of_eq (show ab.1.val * 2 + ab.2.val < 8 by omega) (by norm_num)⟩

private def fiveABEquiv : fiveIndWX 1 ≃ Fin 4 × Fin 2 where
  toFun x := (fiveSplitA x, fiveSplitB x)
  invFun := fiveJoinAB
  left_inv x := Fin.ext (by simp [fiveJoinAB, fiveSplitA, fiveSplitB]; omega)
  right_inv ab := Prod.ext (Fin.ext (by simp [fiveSplitA, fiveJoinAB]; omega))
    (Fin.ext (by simp [fiveSplitB, fiveJoinAB]; omega))

private abbrev FiveIndΩ :=
  ((∀ i : Fin 5, fiveIndWX i) × (∀ i : Fin 5, fiveIndWY i) ×
    (∀ i : relayNodes 5, fiveIndWYhat i.1))

private def fiveWXCast {a b : Fin 5} (h : a = b) (x : fiveIndWX a) : fiveIndWX b :=
  Fin.cast (by rw [h]) x

private def fiveWYhatCast {a b : Fin 5} (h : a = b) (x : fiveIndWYhat a) : fiveIndWYhat b :=
  Fin.cast (by rw [h]) x

private def piThreeFin5Equiv (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ i : ↥({a, b, c} : Finset (Fin 5)), fiveIndWX i.1) ≃
      fiveIndWX a × fiveIndWX b × fiveIndWX c where
  toFun g := (g ⟨a, by simp⟩, g ⟨b, by simp⟩, g ⟨c, by simp⟩)
  invFun t i :=
    if ha : i.1 = a then fiveWXCast ha.symm t.1
    else if hb : i.1 = b then fiveWXCast hb.symm t.2.1
    else fiveWXCast (by
      have hm := i.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> simp_all : c = i.1) t.2.2
  left_inv g := funext fun ⟨v, hv⟩ ↦ by
    by_cases ha : v = a
    · subst ha; apply Fin.ext; simp [fiveWXCast]
    · by_cases hb : v = b
      · subst hb; apply Fin.ext; simp [ha, fiveWXCast]
      · have hc : v = c := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with h | h | h <;> simp_all
        subst hc; apply Fin.ext; simp [ha, hb, fiveWXCast]
  right_inv t := Prod.ext (by apply Fin.ext; simp [fiveWXCast])
    (Prod.ext (by apply Fin.ext; simp [hab.symm, fiveWXCast])
      (by apply Fin.ext; simp [hac.symm, hbc.symm, fiveWXCast]))

private lemma fiveInd_entropy_x0 : entropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 0) = 2 := by
  let _ := instUniqueFiveIndWXDest
  have h0 : sourceNode 5 fiveIndHd = (0 : Fin 5) := by ext; simp [sourceNode_val]
  let e0 : fiveIndWX (sourceNode 5 fiveIndHd) ≃ fiveIndWX 0 :=
    { toFun := fun x ↦ Fin.cast (by rw [h0]) x, invFun := fun x ↦ Fin.cast (by rw [h0]) x
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
  have he := entropyRVBits_equiv fiveIndJointPMF e0 (fun ω ↦ ω.1 (sourceNode 5 fiveIndHd))
    (fun ω ↦ ω.1 0) (fun ω ↦ Fin.ext (congrArg (fun j : Fin 5 ↦ (ω.1 j).val) h0))
  have hs := entropyRVBits_cf_source_uniform fiveIndHd fiveIndPX fiveIndPYhat fiveIndW
  have hc : Fintype.card (fiveIndWX (sourceNode 5 fiveIndHd)) = 2 ^ 2 := by rw [h0]; norm_num
  rw [hc, logb_two_pow_nat] at hs
  norm_num at hs; exact he.symm.trans hs

private lemma fiveInd_entropy_x1 : entropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 1) = 3 := by
  let _ := instUniqueFiveIndWXDest
  have hs := entropyRVBits_cf_relay_uniform fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat fiveIndW
    fiveIndR1 rfl
  have hc : Fintype.card (fiveIndWX 1) = 2 ^ 3 := by norm_num
  rw [show fiveIndR1.1 = 1 from rfl, hc, logb_two_pow_nat] at hs
  norm_num at hs; exact hs

private lemma fiveInd_entropy_x2 : entropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 2) = 3 := by
  let _ := instUniqueFiveIndWXDest
  have hs := entropyRVBits_cf_relay_uniform fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat fiveIndW
    fiveIndR2 rfl
  have hc : Fintype.card (fiveIndWX 2) = 2 ^ 3 := by norm_num
  rw [show fiveIndR2.1 = 2 from rfl, hc, logb_two_pow_nat] at hs
  norm_num at hs; exact hs

private lemma fiveInd_entropy_x3 : entropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 3) = 4 := by
  let _ := instUniqueFiveIndWXDest
  have hs := entropyRVBits_cf_relay_uniform fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat fiveIndW
    fiveIndR3 rfl
  have hc : Fintype.card (fiveIndWX 3) = 2 ^ 4 := by norm_num
  rw [show fiveIndR3.1 = 3 from rfl, hc, logb_two_pow_nat] at hs
  norm_num at hs; exact hs

private lemma fiveInd_condEntropy_x0_of_factor {β : Type*} [Fintype β] (V : FiveIndΩ → β)
    (f : (fiveIndWX 1 × fiveIndWX 2 × fiveIndWX 3) → β)
    (hsupp : ∀ ω, fiveIndJointPMF ω ≠ 0 → V ω = f (ω.1 1, ω.1 2, ω.1 3)) :
    condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 0) V = 2 := by
  let _ := instUniqueFiveIndWXDest
  have hind : condEntropyRVBits fiveIndJointPMF (xSubRV {0}) (xSubRV {1, 2, 3}) =
      entropyRVBits fiveIndJointPMF (xSubRV {0}) :=
    condEntropyRVBits_xSubRV_of_disjoint fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat
      fiveIndW (by decide : Disjoint ({(0 : Fin 5)} : Finset (Fin 5)) {1, 2, 3})
  have hL1 := condEntropyRVBits_equiv_left fiveIndJointPMF (piFinsetSingletonEquiv 0)
    (xSubRV {0}) (fun ω ↦ ω.1 0) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
    (xSubRV {1, 2, 3})
  have hR1 := condEntropyRVBits_equiv_right fiveIndJointPMF
    (piThreeFin5Equiv 1 2 3 (by decide) (by decide) (by decide)) (fun ω ↦ ω.1 0)
    (xSubRV {1, 2, 3}) (fun ω ↦ (ω.1 1, ω.1 2, ω.1 3))
    (fun _ ↦ by simp [piThreeFin5Equiv, xSubRV_apply])
  have hE : entropyRVBits fiveIndJointPMF (xSubRV {0}) = 2 := by
    rw [entropyRVBits_equiv _ (piFinsetSingletonEquiv 0) (xSubRV {0}) (fun ω ↦ ω.1 0)
      (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])]
    exact fiveInd_entropy_x0
  have hlow := condEntropy_le_of_support_factor fiveIndJointPMF (fun ω ↦ ω.1 0) V
    (fun ω ↦ (ω.1 1, ω.1 2, ω.1 3)) f hsupp
  have hupp := (condEntropyRVBits_le_entropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 0) V).trans_eq
    fiveInd_entropy_x0
  linarith

private lemma fiveInd_condEntropy_x1_given_023 :
    condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 1)
      (fun ω ↦ (ω.1 0, ω.1 2, ω.1 3)) = 3 := by
  let _ := instUniqueFiveIndWXDest
  have hind : condEntropyRVBits fiveIndJointPMF (xSubRV {1}) (xSubRV {0, 2, 3}) =
      entropyRVBits fiveIndJointPMF (xSubRV {1}) :=
    condEntropyRVBits_xSubRV_of_disjoint fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat
      fiveIndW (by decide : Disjoint ({(1 : Fin 5)} : Finset (Fin 5)) {0, 2, 3})
  have hL1 := condEntropyRVBits_equiv_left fiveIndJointPMF (piFinsetSingletonEquiv 1)
    (xSubRV {1}) (fun ω ↦ ω.1 1) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
    (xSubRV {0, 2, 3})
  have hR1 := condEntropyRVBits_equiv_right fiveIndJointPMF
    (piThreeFin5Equiv 0 2 3 (by decide) (by decide) (by decide)) (fun ω ↦ ω.1 1)
    (xSubRV {0, 2, 3}) (fun ω ↦ (ω.1 0, ω.1 2, ω.1 3))
    (fun _ ↦ by simp [piThreeFin5Equiv, xSubRV_apply])
  have hE : entropyRVBits fiveIndJointPMF (xSubRV {1}) = 3 := by
    rw [entropyRVBits_equiv _ (piFinsetSingletonEquiv 1) (xSubRV {1}) (fun ω ↦ ω.1 1)
      (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])]
    exact fiveInd_entropy_x1
  linarith

private lemma fiveInd_condEntropy_B_of_factor {β : Type*} [Fintype β] (V : FiveIndΩ → β)
    (f : (fiveIndWX 0 × Fin 4 × fiveIndWX 2 × fiveIndWX 3) → β)
    (hsupp : ∀ ω, fiveIndJointPMF ω ≠ 0 →
      V ω = f (ω.1 0, fiveSplitA (ω.1 1), ω.1 2, ω.1 3)) :
    condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1)) V = 1 := by
  have hchain : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 1)
        (fun ω ↦ (ω.1 0, ω.1 2, ω.1 3)) =
      condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitA (ω.1 1))
        (fun ω ↦ (ω.1 0, ω.1 2, ω.1 3)) +
      condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
        (fun ω ↦ (fiveSplitA (ω.1 1), (ω.1 0, ω.1 2, ω.1 3))) := by
    rw [condEntropyRVBits_equiv_left fiveIndJointPMF fiveABEquiv (fun ω ↦ ω.1 1)
      (fun ω ↦ (fiveSplitA (ω.1 1), fiveSplitB (ω.1 1))) (fun _ ↦ rfl),
      condEntropyRVBits_equiv_left fiveIndJointPMF (Equiv.prodComm (Fin 4) (Fin 2))
        (fun ω ↦ (fiveSplitA (ω.1 1), fiveSplitB (ω.1 1)))
        (fun ω ↦ (fiveSplitB (ω.1 1), fiveSplitA (ω.1 1))) (fun _ ↦ rfl),
      condEntropyRVBits_prod_left]
  have hA_le : condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitA (ω.1 1))
      (fun ω ↦ (ω.1 0, ω.1 2, ω.1 3)) ≤ 2 := by
    have h := (condEntropyRVBits_le_entropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitA (ω.1 1))
      (fun ω ↦ (ω.1 0, ω.1 2, ω.1 3))).trans
      (entropyRVBits_le_logb_card fiveIndJointPMF (fun ω ↦ fiveSplitA (ω.1 1)))
    have hc : Fintype.card (Fin 4) = 2 ^ 2 := by norm_num
    rw [hc, logb_two_pow_nat] at h; norm_num at h; exact h
  have hB_le : condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
      (fun ω ↦ (fiveSplitA (ω.1 1), (ω.1 0, ω.1 2, ω.1 3))) ≤ 1 := by
    have h := (condEntropyRVBits_le_entropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
      (fun ω ↦ (fiveSplitA (ω.1 1), (ω.1 0, ω.1 2, ω.1 3)))).trans
      (entropyRVBits_le_logb_card fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1)))
    have hc : Fintype.card (Fin 2) = 2 ^ 1 := by norm_num
    rw [hc, logb_two_pow_nat] at h; norm_num at h; exact h
  let eR : (Fin 4 × (fiveIndWX 0 × fiveIndWX 2 × fiveIndWX 3)) ≃
      (fiveIndWX 0 × Fin 4 × fiveIndWX 2 × fiveIndWX 3) :=
    { toFun t := (t.2.1, t.1, t.2.2.1, t.2.2.2), invFun t := (t.2.1, (t.1, t.2.2.1, t.2.2.2))
      left_inv _ := rfl, right_inv _ := rfl }
  have hB_full : condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
      (fun ω ↦ (ω.1 0, fiveSplitA (ω.1 1), ω.1 2, ω.1 3)) = 1 := by
    rw [← condEntropyRVBits_equiv_right fiveIndJointPMF eR (fun ω ↦ fiveSplitB (ω.1 1))
      (fun ω ↦ (fiveSplitA (ω.1 1), (ω.1 0, ω.1 2, ω.1 3)))
      (fun ω ↦ (ω.1 0, fiveSplitA (ω.1 1), ω.1 2, ω.1 3)) (fun _ ↦ rfl)]
    linarith [fiveInd_condEntropy_x1_given_023]
  have hlow := condEntropy_le_of_support_factor fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1)) V
    (fun ω ↦ (ω.1 0, fiveSplitA (ω.1 1), ω.1 2, ω.1 3)) f hsupp
  have hupp :=
    (condEntropyRVBits_le_entropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1)) V).trans
      (entropyRVBits_le_logb_card fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1)))
  have hc : Fintype.card (Fin 2) = 2 ^ 1 := by norm_num
  rw [hc, logb_two_pow_nat] at hupp; norm_num at hupp; linarith

private lemma fiveInd_condEntropy_x2_of_factor {β : Type*} [Fintype β] (V : FiveIndΩ → β)
    (f : (fiveIndWX 0 × fiveIndWX 1 × fiveIndWX 3) → β)
    (hsupp : ∀ ω, fiveIndJointPMF ω ≠ 0 → V ω = f (ω.1 0, ω.1 1, ω.1 3)) :
    condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 2) V = 3 := by
  let _ := instUniqueFiveIndWXDest
  have hind : condEntropyRVBits fiveIndJointPMF (xSubRV {2}) (xSubRV {0, 1, 3}) =
      entropyRVBits fiveIndJointPMF (xSubRV {2}) :=
    condEntropyRVBits_xSubRV_of_disjoint fiveIndHd fiveIndPX1 fiveIndPX fiveIndPYhat
      fiveIndW (by decide : Disjoint ({(2 : Fin 5)} : Finset (Fin 5)) {0, 1, 3})
  have hL1 := condEntropyRVBits_equiv_left fiveIndJointPMF (piFinsetSingletonEquiv 2)
    (xSubRV {2}) (fun ω ↦ ω.1 2) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
    (xSubRV {0, 1, 3})
  have hR1 := condEntropyRVBits_equiv_right fiveIndJointPMF
    (piThreeFin5Equiv 0 1 3 (by decide) (by decide) (by decide)) (fun ω ↦ ω.1 2)
    (xSubRV {0, 1, 3}) (fun ω ↦ (ω.1 0, ω.1 1, ω.1 3))
    (fun _ ↦ by simp [piThreeFin5Equiv, xSubRV_apply])
  have hE : entropyRVBits fiveIndJointPMF (xSubRV {2}) = 3 := by
    rw [entropyRVBits_equiv _ (piFinsetSingletonEquiv 2) (xSubRV {2}) (fun ω ↦ ω.1 2)
      (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])]
    exact fiveInd_entropy_x2
  have hlow := condEntropy_le_of_support_factor fiveIndJointPMF (fun ω ↦ ω.1 2) V
    (fun ω ↦ (ω.1 0, ω.1 1, ω.1 3)) f hsupp
  have hupp := (condEntropyRVBits_le_entropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 2) V).trans_eq
    fiveInd_entropy_x2
  linarith

private lemma fiveInd_nodeJoint_one : nodeJointEntropyBits fiveIndJointPMF fiveIndR1 = 5 := by
  rw [nodeJointEntropyBits_def, entropyRVBits_prod_eq_left, fiveInd_entropy_x1]
  have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR1) (fun ω ↦ ω.1 1) = 2 := by
    rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
      (fun ω ↦ ω.2.2 fiveIndR1) (fun ω ↦ ω.1 0) (fun ω ↦ ω.1 1)
      (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.1)]
    exact fiveInd_condEntropy_x0_of_factor (fun ω ↦ ω.1 1) (fun t ↦ t.1) (fun _ _ ↦ rfl)
  linarith

private lemma fiveInd_nodeJoint_two : nodeJointEntropyBits fiveIndJointPMF fiveIndR2 = 4 := by
  rw [nodeJointEntropyBits_def, entropyRVBits_prod_eq_left, fiveInd_entropy_x2]
  have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR2) (fun ω ↦ ω.1 2) = 1 := by
    rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
      (fun ω ↦ ω.2.2 fiveIndR2) (fun ω ↦ fiveSplitB (ω.1 1)) (fun ω ↦ ω.1 2)
      (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.1)]
    exact fiveInd_condEntropy_B_of_factor (fun ω ↦ ω.1 2) (fun t ↦ t.2.2.1) (fun _ _ ↦ rfl)
  linarith

private lemma fiveInd_nodeJoint_three : nodeJointEntropyBits fiveIndJointPMF fiveIndR3 = 7 := by
  rw [nodeJointEntropyBits_def, entropyRVBits_prod_eq_left, fiveInd_entropy_x3]
  have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR3) (fun ω ↦ ω.1 3) = 3 := by
    rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
      (fun ω ↦ ω.2.2 fiveIndR3) (fun ω ↦ ω.1 2) (fun ω ↦ ω.1 3)
      (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.2)]
    exact fiveInd_condEntropy_x2_of_factor (fun ω ↦ ω.1 3) (fun t ↦ t.2.2) (fun _ _ ↦ rfl)
  linarith

/-- Exact formula for `sumNodeJointEntropyBits` on any relay subset of the $5$-node network. -/
lemma fiveInd_sumNodeJoint_subset {S : Finset (Fin 5)} :
    sumNodeJointEntropyBits fiveIndJointPMF S =
      (if (1 : Fin 5) ∈ S then (5 : ℝ) else 0) +
      (if (2 : Fin 5) ∈ S then 4 else 0) +
      (if (3 : Fin 5) ∈ S then 7 else 0) := by
  rw [sumNodeJointEntropyBits_def]
  have hsub : Finset.univ = ({fiveIndR1, fiveIndR2, fiveIndR3} : Finset (relayNodes 5)) := by
    ext i; rcases fiveInd_relay_cases i with rfl | rfl | rfl <;> simp
  rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    fiveInd_nodeJoint_one, fiveInd_nodeJoint_two, fiveInd_nodeJoint_three]
  simp; ring

/-- Exact formula for `rateSum fiveIndRhat` on any relay subset of the $5$-node network. -/
lemma fiveInd_rateSum_subset {S : Finset (Fin 5)} :
    rateSum fiveIndRhat S =
      (if (1 : Fin 5) ∈ S then (5 / 2 : ℝ) else 0) +
      (if (2 : Fin 5) ∈ S then 3 / 2 else 0) +
      (if (3 : Fin 5) ∈ S then 7 / 2 else 0) := by
  rw [rateSum_def]
  have hsub : Finset.univ = ({fiveIndR1, fiveIndR2, fiveIndR3} : Finset (relayNodes 5)) := by
    ext i; rcases fiveInd_relay_cases i with rfl | rfl | rfl <;> simp
  rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [fiveIndRhat]; ring

/-- The rate vector `fiveIndRhat` satisfies the covering condition
`I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i` for every relay `i : relayNodes 5`. -/
theorem fiveInd_covering :
    ∀ i : relayNodes 5, relayCondMI fiveIndJointPMF i < fiveIndRhat i := by
  intro i
  rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub]
  rcases fiveInd_relay_cases i with rfl | rfl | rfl
  · have h1 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR1) (fun ω ↦ ω.1 1) = 2 := by
      rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
        (fun ω ↦ ω.2.2 fiveIndR1) (fun ω ↦ ω.1 0) (fun ω ↦ ω.1 1)
        (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.1)]
      exact fiveInd_condEntropy_x0_of_factor (fun ω ↦ ω.1 1) (fun t ↦ t.1) (fun _ _ ↦ rfl)
    have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR1)
        (fun ω ↦ (ω.2.1 1, ω.1 1)) = 0 :=
      condEntropyRVBits_eq_zero_of_support_eq fiveIndJointPMF _ _ Prod.fst
        fun ω hω ↦ Fin.ext ((fiveIndJointPMF_support_eq ω hω).2.2.2.2.1.trans
          (fiveIndJointPMF_support_eq ω hω).1.symm)
    have hr : fiveIndRhat fiveIndR1 = 5 / 2 := by norm_num [fiveIndRhat, fiveIndR1]
    rw [hr]; linarith
  · have h1 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR2) (fun ω ↦ ω.1 2) = 1 := by
      rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
        (fun ω ↦ ω.2.2 fiveIndR2) (fun ω ↦ fiveSplitB (ω.1 1)) (fun ω ↦ ω.1 2)
        (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.1)]
      exact fiveInd_condEntropy_B_of_factor (fun ω ↦ ω.1 2) (fun t ↦ t.2.2.1) (fun _ _ ↦ rfl)
    have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR2)
        (fun ω ↦ (ω.2.1 2, ω.1 2)) = 0 :=
      condEntropyRVBits_eq_zero_of_support_eq fiveIndJointPMF _ _ Prod.fst
        fun ω hω ↦ Fin.ext ((fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.1.trans
          (fiveIndJointPMF_support_eq ω hω).2.1.symm)
    have hr : fiveIndRhat fiveIndR2 = 3 / 2 := by norm_num [fiveIndRhat, fiveIndR2]
    rw [hr]; linarith
  · have h1 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR3) (fun ω ↦ ω.1 3) = 3 := by
      rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
        (fun ω ↦ ω.2.2 fiveIndR3) (fun ω ↦ ω.1 2) (fun ω ↦ ω.1 3)
        (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.2)]
      exact fiveInd_condEntropy_x2_of_factor (fun ω ↦ ω.1 3) (fun t ↦ t.2.2) (fun _ _ ↦ rfl)
    have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR3)
        (fun ω ↦ (ω.2.1 3, ω.1 3)) = 0 :=
      condEntropyRVBits_eq_zero_of_support_eq fiveIndJointPMF _ _ Prod.fst
        fun ω hω ↦ Fin.ext ((fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.2.trans
          (fiveIndJointPMF_support_eq ω hω).2.2.1.symm)
    have hr : fiveIndRhat fiveIndR3 = 7 / 2 := by norm_num [fiveIndRhat, fiveIndR3]
    rw [hr]; linarith

end FiveNodeEntropy

section FiveNodeCompositeAndL0

private lemma fiveInd_singleLayering_lce_terms {S : Finset (Fin 5)} (hS : S ⊆ relayNodes 5) :
    let L0 := singleLayering 5 fiveIndHd
    layerCondEntropy L0.three_le fiveIndJointPMF (L0.activeSet S) (L0.condSet S) 0 =
      condEntropyRVBits fiveIndJointPMF (xSubRV S)
        (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) ∧
    layerCondEntropy L0.three_le fiveIndJointPMF (L0.activeSet S) (L0.condSet S) 1 =
      condEntropyRVBits fiveIndJointPMF (yhatSubRV S)
        (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ S) ω,
          yDestRV fiveIndHd ω)) := by
  let L0 := singleLayering 5 fiveIndHd
  have hnum : L0.numLayers = 1 := singleLayering_numLayers 5 fiveIndHd
  have ha0 : L0.activeSet S 0 = S := by
    have hlayer := L0.layerSet_coe ⟨0, by rw [hnum]; decide⟩
    change L0.layerSet 0 = L0.layers ⟨0, by rw [hnum]; decide⟩ at hlayer
    rw [L0.activeSet_def, hlayer, singleLayering_layers 5 fiveIndHd]
    exact Finset.inter_eq_left.mpr hS
  have ham1 : L0.activeSet S (-1) = ∅ := L0.activeSet_of_neg S (by decide)
  have ha1 : L0.activeSet S 1 = ∅ := L0.activeSet_of_ge S (by rw [hnum]; omega)
  have hc0 : L0.condSet S 0 = relayNodes 5 \ S := by
    rw [L0.condSet_def, L0.prefixLayers_of_ge_numLayers_sub_one (by rw [hnum]; omega), ha0]
  have hcm1 : L0.condSet S (-1) = ∅ := by
    rw [L0.condSet_def, L0.prefixLayers_of_neg (by decide), ham1, Finset.empty_sdiff]
  have hc1 : L0.condSet S 1 = relayNodes 5 := by
    rw [L0.condSet_def, L0.prefixLayers_of_ge_numLayers_sub_one (by rw [hnum]; omega),
      ha1, Finset.sdiff_empty]
  refine ⟨?_, ?_⟩
  · rw [layerCondEntropy_def, show (0 : ℤ) - 1 = -1 by ring]
    let _ := subsingleton_yhatSub_of_empty (Yhat := fiveIndWYhat) ham1
    let _ := subsingleton_yhatSub_of_empty (Yhat := fiveIndWYhat) hcm1
    rw [condEntropy_drop_snd]
    let eR : ((∀ i : ↥(L0.condSet S 0), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ L0.condSet S (-1)}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 L0.three_le)) ≃
        ((∀ i : ↥(relayNodes 5 \ S), fiveIndWX i.1) × fiveIndWY (destNode 5 fiveIndHd)) :=
      { toFun t := (fun i ↦ t.1 ⟨i.1, by rw [hc0]; exact i.2⟩, t.2.2)
        invFun t := (fun i ↦ t.1 ⟨i.1, by rw [← hc0]; exact i.2⟩, default, t.2)
        left_inv t := Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)
        right_inv _ := rfl }
    have hL := condEntropyRVBits_equiv_left fiveIndJointPMF
      (piFinsetCongr (α := fiveIndWX) ha0) (xSubRV (L0.activeSet S 0)) (xSubRV S)
      (fun ω ↦ funext fun i ↦ by simp)
      (fun ω ↦ (xSubRV (L0.condSet S 0) ω, yhatSubRV (L0.condSet S (-1)) ω,
        yDestRV L0.three_le ω))
    have hR := condEntropyRVBits_equiv_right fiveIndJointPMF eR (xSubRV S)
      (fun ω ↦ (xSubRV (L0.condSet S 0) ω, yhatSubRV (L0.condSet S (-1)) ω,
        yDestRV L0.three_le ω))
      (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω))
      (fun ω ↦ Prod.ext (funext fun i ↦ by simp [eR, xSubRV_apply]) rfl)
    exact hL.trans hR
  · rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
    let _ := subsingleton_xSub_of_empty (X := fiveIndWX) ha1
    rw [condEntropy_drop_fst]
    let eR : ((∀ i : ↥(L0.condSet S 1), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ L0.condSet S 0}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 L0.three_le)) ≃
        ((∀ i : ↥(relayNodes 5), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ S}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 fiveIndHd)) :=
      { toFun t := (fun i ↦ t.1 ⟨i.1, by rw [hc1]; exact i.2⟩,
          fun j ↦ t.2.1 ⟨j.1, by rw [hc0]; exact j.2⟩, t.2.2)
        invFun t := (fun i ↦ t.1 ⟨i.1, by rw [← hc1]; exact i.2⟩,
          fun j ↦ t.2.1 ⟨j.1, by rw [← hc0]; exact j.2⟩, t.2.2)
        left_inv _ := rfl, right_inv _ := rfl }
    have hL := condEntropyRVBits_equiv_left fiveIndJointPMF
      (yhatSubCongr (Yhat := fiveIndWYhat) ha0) (yhatSubRV (L0.activeSet S 0)) (yhatSubRV S)
      (fun ω ↦ funext fun i ↦ by simp)
      (fun ω ↦ (xSubRV (L0.condSet S 1) ω, yhatSubRV (L0.condSet S 0) ω,
        yDestRV L0.three_le ω))
    have hR := condEntropyRVBits_equiv_right fiveIndJointPMF eR (yhatSubRV S)
      (fun ω ↦ (xSubRV (L0.condSet S 1) ω, yhatSubRV (L0.condSet S 0) ω,
        yDestRV L0.three_le ω))
      (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ S) ω,
        yDestRV fiveIndHd ω))
      (fun ω ↦ Prod.ext (funext fun i ↦ by simp [eR, xSubRV_apply])
        (Prod.ext (funext fun j ↦ by simp [eR, yhatSubRV_apply]) rfl))
    exact hL.trans hR

private lemma fiveInd_singleLayering_bound_sub {S : Finset (Fin 5)} (hS : S ⊆ relayNodes 5) :
    layerRateBound fiveIndJointPMF (singleLayering 5 fiveIndHd) S =
      sumNodeJointEntropyBits fiveIndJointPMF S -
        (condEntropyRVBits fiveIndJointPMF (xSubRV S)
          (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) +
        condEntropyRVBits fiveIndJointPMF (yhatSubRV S)
          (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ S) ω,
            yDestRV fiveIndHd ω))) := by
  rw [layerRateBound_def, singleLayering_numLayers 5 fiveIndHd, Nat.cast_one]
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide),
    (fiveInd_singleLayering_lce_terms hS).1, (fiveInd_singleLayering_lce_terms hS).2]

private lemma fiveInd_singleLayering_le_composite {S : Finset (Fin 5)} (hS : S ⊆ relayNodes 5) :
    layerRateBound fiveIndJointPMF (singleLayering 5 fiveIndHd) S ≤
      compositeRateBound fiveIndHd fiveIndJointPMF S := by
  rw [fiveInd_singleLayering_bound_sub hS, compositeRateBound_def]
  have hsplit := condEntropyRVBits_prod_left fiveIndJointPMF (yhatSubRV S) (xSubRV S)
    (fun ω ↦ (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω))
  let g : ((∀ i : ↥(relayNodes 5 \ S), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ S}, fiveIndWYhat i.1.1)) ×
        fiveIndWY (destNode 5 fiveIndHd) →
      ((∀ i : ↥(relayNodes 5 \ S), fiveIndWX i.1) × fiveIndWY (destNode 5 fiveIndHd)) :=
    fun t ↦ (t.1.1, t.2)
  have hcomp : (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) =
      g ∘ fun ω ↦ (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω) := by
    funext ω; simp [g, xySubRV_apply]
  have h1 : condEntropyRVBits fiveIndJointPMF (xSubRV S)
        (fun ω ↦ (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) ≤
      condEntropyRVBits fiveIndJointPMF (xSubRV S)
        (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) := by
    rw [hcomp]
    exact condEntropyRVBits_le_comp_right fiveIndJointPMF (xSubRV S)
      (fun ω ↦ (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) g
  let eR : ((∀ i : ↥S, fiveIndWX i.1) ×
      ((∀ i : ↥(relayNodes 5 \ S), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ S}, fiveIndWYhat i.1.1)) ×
      fiveIndWY (destNode 5 fiveIndHd)) ≃
      ((∀ i : ↥(relayNodes 5), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ S}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 fiveIndHd)) :=
    { toFun t :=
        (fun i ↦ if hi : i.1 ∈ S then t.1 ⟨i.1, hi⟩
          else t.2.1.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩, t.2.1.2, t.2.2)
      invFun t := (fun i ↦ t.1 ⟨i.1, hS i.2⟩,
        (fun i ↦ t.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, t.2.1), t.2.2)
      left_inv t := Prod.ext (funext fun i ↦ by simp [i.2]) (Prod.ext
        (Prod.ext (funext fun i ↦ by simp [(Finset.mem_sdiff.mp i.2).2]) rfl) rfl)
      right_inv t := Prod.ext (funext fun i ↦ by by_cases hi : i.1 ∈ S <;> simp [hi]) rfl }
  have h2 : condEntropyRVBits fiveIndJointPMF (yhatSubRV S)
        (fun ω ↦ (xSubRV S ω, (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω))) =
      condEntropyRVBits fiveIndJointPMF (yhatSubRV S)
        (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ S) ω,
          yDestRV fiveIndHd ω)) :=
    condEntropyRVBits_equiv_right fiveIndJointPMF eR (yhatSubRV S) _ _ (fun ω ↦ by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun j ↦ ?_) rfl)
      · by_cases hi : i.1 ∈ S
        · simp [eR, xSubRV_apply]
        · simp [eR, xySubRV_apply, xSubRV_apply]
      · simp [eR, xySubRV_apply, yhatSubRV_apply])
  have hxy : condEntropyRVBits fiveIndJointPMF (xySubRV S)
        (fun ω ↦ (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) =
      condEntropyRVBits fiveIndJointPMF (fun ω ↦ (yhatSubRV S ω, xSubRV S ω))
        (fun ω ↦ (xySubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) :=
    condEntropyRVBits_equiv_left fiveIndJointPMF (Equiv.prodComm _ _) (xySubRV S)
      (fun ω ↦ (yhatSubRV S ω, xSubRV S ω)) (fun _ ↦ by simp [xySubRV_apply]) _
  linarith

private lemma fiveInd_condEntropy_yhatSub_le (S : Finset (Fin 5)) :
    condEntropyRVBits fiveIndJointPMF (yhatSubRV S)
      (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ S) ω,
        yDestRV fiveIndHd ω)) ≤ if (1 : Fin 5) ∈ S then 2 else 0 := by
  let κ := Fin (if (1 : Fin 5) ∈ S then 4 else 1)
  let K : FiveIndΩ → κ :=
    fun ω ↦ if h1 : (1 : Fin 5) ∈ S then Fin.cast (by simp [h1]) (ω.1 0) else 0
  let f : κ × ((∀ i : ↥(relayNodes 5), fiveIndWX i.1) ×
      (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ S}, fiveIndWYhat i.1.1) ×
      fiveIndWY (destNode 5 fiveIndHd)) →
      (∀ i : {i : relayNodes 5 // i.1 ∈ S}, fiveIndWYhat i.1.1) :=
    fun t j ↦
      if hj1 : j.1 = fiveIndR1 then
        if h1 : (1 : Fin 5) ∈ S then Fin.cast (by simp [hj1, fiveIndR1, h1]) t.1
        else Fin.cast (by simp [hj1, fiveIndR1]) (0 : Fin 4)
      else if hj2 : j.1 = fiveIndR2 then
        ⟨(t.2.1 ⟨1, by rw [relayNodes_fiveInd_eq]; decide⟩).val % 2, by
          have : j.1.1 = 2 := congrArg Subtype.val hj2
          simp [this]; omega⟩
      else
        Fin.cast (by
          rcases fiveInd_relay_cases j.1 with h | h | h
          · exact False.elim (hj1 h)
          · exact False.elim (hj2 h)
          · simp [congrArg Subtype.val h])
          (t.2.1 ⟨2, by rw [relayNodes_fiveInd_eq]; decide⟩)
  have hle := condEntropy_le_logb_card_of_support_factor fiveIndJointPMF (yhatSubRV S)
    (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω))
    K f fun ω hω ↦ funext fun ⟨j, hj⟩ ↦ by
      have hs := fiveIndJointPMF_support_eq ω hω
      rcases fiveInd_relay_cases j with rfl | rfl | rfl
      · have h1 : (1 : Fin 5) ∈ S := hj
        apply Fin.ext
        simp [yhatSubRV_apply, f, K, h1, fiveIndR1, hs.2.2.2.2.1]; rfl
      · apply Fin.ext; simp [yhatSubRV_apply, f, fiveIndR2, hs.2.2.2.2.2.1]
      · apply Fin.ext; simp [yhatSubRV_apply, f, fiveIndR3, hs.2.2.2.2.2.2]
  have hcard : Real.logb 2 (Fintype.card κ) = if (1 : Fin 5) ∈ S then 2 else 0 := by
    dsimp only [κ]; split_ifs
    · have : Fintype.card (Fin 4) = 2 ^ 2 := by norm_num
      rw [this, logb_two_pow_nat]; norm_num
    · simp
  linarith

private lemma fiveInd_condEntropy_xSub_le {S : Finset (Fin 5)} (hS : S ⊆ relayNodes 5) :
    condEntropyRVBits fiveIndJointPMF (xSubRV S)
      (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) ≤
      (if (1 : Fin 5) ∈ S then (1 : ℝ) else 0) + (if (2 : Fin 5) ∈ S then 3 else 0) := by
  let κ := Fin (if (1 : Fin 5) ∈ S then 2 else 1) × Fin (if (2 : Fin 5) ∈ S then 8 else 1)
  let K : FiveIndΩ → κ := fun ω ↦
    (if h1 : (1 : Fin 5) ∈ S then Fin.cast (by simp [h1]) (fiveSplitB (ω.1 1)) else 0,
     if h2 : (2 : Fin 5) ∈ S then Fin.cast (by simp [h2]) (ω.1 2) else 0)
  have hdv : (destNode 5 fiveIndHd).val = 4 := destNode_val 5 fiveIndHd
  let f : κ × ((∀ i : ↥(relayNodes 5 \ S), fiveIndWX i.1) ×
      fiveIndWY (destNode 5 fiveIndHd)) → (∀ i : ↥S, fiveIndWX i.1) :=
    fun t i ↦
      if hi1 : i.1.val = 1 then ⟨(t.2.2.val / 16) * 2 + t.1.1.val, by
        have h1 : (1 : Fin 5) ∈ S := by rw [← (Fin.ext hi1 : i.1 = 1)]; exact i.2
        have h1lt : t.1.1.val < 2 := by
          have h := t.1.1.isLt; simp only [h1, ↓reduceIte] at h; exact h
        have hylt : t.2.2.val < 64 := lt_of_lt_of_eq t.2.2.isLt (by rw [hdv]; norm_num)
        simp [hi1]; omega⟩
      else if hi2 : i.1.val = 2 then Fin.cast (by
        have h2 : (2 : Fin 5) ∈ S := by rw [← (Fin.ext hi2 : i.1 = 2)]; exact i.2
        simp [hi2, h2]) t.1.2
      else ⟨t.2.2.val % 16, by
        have hi3 : i.1.val = 3 := by
          have hm := hS i.2; rw [relayNodes_fiveInd_eq] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact False.elim (hi1 (congrArg Fin.val h))
          · exact False.elim (hi2 (congrArg Fin.val h))
          · exact congrArg Fin.val h
        simp [hi3]; omega⟩
  have hle := condEntropy_le_logb_card_of_support_factor fiveIndJointPMF (xSubRV S)
    (fun ω ↦ (xSubRV (relayNodes 5 \ S) ω, yDestRV fiveIndHd ω)) K f
    fun ω hω ↦ funext fun ⟨i, hi⟩ ↦ by
      have hs := fiveIndJointPMF_support_eq ω hω
      have hm := hS hi; rw [relayNodes_fiveInd_eq] at hm
      have hdvω : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
        congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext hdv)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · apply Fin.ext; simp only [xSubRV_apply, yDestRV_apply, f, Fin.val_one, ↓reduceDIte, K, hi]
        rw [hdvω, hs.2.2.2.1]
        have h3lt : (ω.1 3).val < 16 := (ω.1 3).isLt
        simp [fiveSplitB]; omega
      · apply Fin.ext; simp [xSubRV_apply, f, K, hi]; rfl
      · apply Fin.ext; simp only [xSubRV_apply, yDestRV_apply, f]
        by_cases h1 : ((3 : Fin 5).val = 1)
        · simp at h1
        · by_cases h2 : ((3 : Fin 5).val = 2)
          · simp at h2
          · simp only [h1, h2, ↓reduceDIte]
            rw [hdvω, hs.2.2.2.1]; have h3lt : (ω.1 3).val < 16 := (ω.1 3).isLt; omega
  have hcard : Real.logb 2 (Fintype.card κ) =
      (if (1 : Fin 5) ∈ S then (1 : ℝ) else 0) + (if (2 : Fin 5) ∈ S then 3 else 0) := by
    dsimp only [κ]; rw [Fintype.card_prod, Nat.cast_mul]
    rw [Real.logb_mul (by positivity) (by positivity)]
    by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S <;>
      simp only [h1, h2, ↓reduceIte]
    · have c1 : Fintype.card (Fin 2) = 2 ^ 1 := by norm_num
      have c2 : Fintype.card (Fin 8) = 2 ^ 3 := by norm_num
      rw [c1, c2, logb_two_pow_nat, logb_two_pow_nat]; norm_num
    · have c1 : Fintype.card (Fin 2) = 2 ^ 1 := by norm_num
      have c2 : Fintype.card (Fin 1) = 1 := by norm_num
      rw [c1, c2, logb_two_pow_nat]; norm_num
    · have c1 : Fintype.card (Fin 1) = 1 := by norm_num
      have c2 : Fintype.card (Fin 8) = 2 ^ 3 := by norm_num
      rw [c1, c2, logb_two_pow_nat]; norm_num
    · have c1 : Fintype.card (Fin 1) = 1 := by norm_num
      rw [c1]; norm_num
  linarith

private lemma fiveInd_L0_strict_of_three_mem {S : Finset (Fin 5)}
    (hS : S ⊆ relayNodes 5) (h3 : (3 : Fin 5) ∈ S) :
    rateSum fiveIndRhat S < layerRateBound fiveIndJointPMF (singleLayering 5 fiveIndHd) S := by
  rw [fiveInd_rateSum_subset, fiveInd_singleLayering_bound_sub hS, fiveInd_sumNodeJoint_subset]
  have hx := fiveInd_condEntropy_xSub_le hS
  have hy := fiveInd_condEntropy_yhatSub_le S
  by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S <;>
    simp only [h1, h2, h3, ↓reduceIte] at hx hy ⊢ <;> linarith

/-- The rate vector `fiveIndRhat` lies in `compositeRateRegion fiveIndHd fiveIndJointPMF`. -/
theorem fiveInd_mem_compositeRateRegion :
    fiveIndRhat ∈ compositeRateRegion fiveIndHd fiveIndJointPMF := by
  rw [mem_compositeRateRegion_iff]
  intro S hS hSne
  rcases fiveInd_relaySub_cases hS hSne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [fiveInd_rateSum_subset, compositeRateBound_def, fiveInd_sumNodeJoint_subset]
    have hle : condEntropyRVBits fiveIndJointPMF (xySubRV {1})
        (fun ω ↦ (xySubRV (relayNodes 5 \ {1}) ω, yDestRV fiveIndHd ω)) ≤
        Real.logb 2 (Fintype.card (Fin 4)) := by
      let r2 : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5)}} :=
        ⟨fiveIndR2, Finset.mem_sdiff.mpr ⟨fiveIndR2.2, by decide⟩⟩
      let f : Fin 4 × ((∀ i : ↥(relayNodes 5 \ {(1 : Fin 5)}), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5)}},
            fiveIndWYhat i.1.1)) × fiveIndWY (destNode 5 fiveIndHd) →
          (∀ i : ↥({(1 : Fin 5)} : Finset (Fin 5)), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ ({(1 : Fin 5)} : Finset (Fin 5))},
            fiveIndWYhat i.1.1) :=
        fun t ↦ (fun i ↦ ⟨((t.2.2.val / 16) * 2 + (t.2.1.2 r2).val), by
          have hdv : (destNode 5 fiveIndHd).val = 4 := destNode_val 5 fiveIndHd
          have hylt : t.2.2.val < 64 := lt_of_lt_of_eq t.2.2.isLt (by rw [hdv]; norm_num)
          have hr2lt : (t.2.1.2 r2).val < 2 := by
            have h := (t.2.1.2 r2).isLt; simp only [r2, fiveIndR2, fiveIndWYhat] at h; exact h
          have hi : i.1 = 1 := Finset.mem_singleton.mp i.2
          exact Nat.lt_of_lt_of_eq (show (t.2.2.val / 16) * 2 + (t.2.1.2 r2).val < 8 by omega)
            (by rw [hi]; norm_num)⟩,
          fun j ↦ Fin.cast (by have hj := Finset.mem_singleton.mp j.2; simp [hj]) t.1)
      refine condEntropy_le_logb_card_of_support_factor fiveIndJointPMF _ _
        (fun ω ↦ ω.2.2 fiveIndR1) f fun ω hω ↦ ?_
      have hs := fiveIndJointPMF_support_eq ω hω
      have hdv : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
        congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext (destNode_val 5 fiveIndHd))
      refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
      · obtain rfl : i = 1 := Finset.mem_singleton.mp hi
        apply Fin.ext
        simp only [xySubRV_apply, xSubRV_apply, yDestRV_apply, yhatSubRV_apply, f]
        rw [hdv, hs.2.2.2.1, hs.2.2.2.2.2.1]
        have h3lt : (ω.1 3).val < 16 := (ω.1 3).isLt; omega
      · obtain rfl : j = fiveIndR1 := Subtype.ext (Finset.mem_singleton.mp hj)
        apply Fin.ext; simp [xySubRV_apply, yhatSubRV_apply, f]
    have hc : Fintype.card (Fin 4) = 2 ^ 2 := by norm_num
    rw [hc, logb_two_pow_nat] at hle; norm_num at hle ⊢; linarith
  · rw [fiveInd_rateSum_subset, compositeRateBound_def, fiveInd_sumNodeJoint_subset]
    have hz : condEntropyRVBits fiveIndJointPMF (xySubRV {2})
        (fun ω ↦ (xySubRV (relayNodes 5 \ {2}) ω, yDestRV fiveIndHd ω)) = 0 := by
      let r1x : ↥(relayNodes 5 \ {(2 : Fin 5)}) :=
        ⟨1, Finset.mem_sdiff.mpr ⟨by simp [mem_relayNodes_iff], by decide⟩⟩
      let r3y : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(2 : Fin 5)}} :=
        ⟨fiveIndR3, Finset.mem_sdiff.mpr ⟨fiveIndR3.2, by decide⟩⟩
      let f : ((∀ i : ↥(relayNodes 5 \ {(2 : Fin 5)}), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(2 : Fin 5)}},
            fiveIndWYhat i.1.1)) × fiveIndWY (destNode 5 fiveIndHd) →
          (∀ i : ↥({(2 : Fin 5)} : Finset (Fin 5)), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ ({(2 : Fin 5)} : Finset (Fin 5))},
            fiveIndWYhat i.1.1) :=
        fun t ↦
          (fun x ↦ Fin.cast (by
              have hx := Finset.mem_singleton.mp x.2; simp [hx, r3y]) (t.1.2 r3y),
            fun j ↦ ⟨(t.1.1 r1x).val % 2, by
              have hj : j.1.1 = 2 := Finset.mem_singleton.mp j.2
              simp [hj, fiveIndWYhat]; omega⟩)
      refine condEntropyRVBits_eq_zero_of_support_eq fiveIndJointPMF _ _ f fun ω hω ↦ ?_
      have hs := fiveIndJointPMF_support_eq ω hω
      refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
      · obtain rfl : i = 2 := Finset.mem_singleton.mp hi
        apply Fin.ext
        simp only [xySubRV_apply, xSubRV_apply, yhatSubRV_apply, f, Fin.val_cast]
        exact hs.2.2.2.2.2.2.symm
      · obtain rfl : j = fiveIndR2 := Subtype.ext (Finset.mem_singleton.mp hj)
        apply Fin.ext
        simp only [xySubRV_apply, xSubRV_apply, yhatSubRV_apply, f, r1x]
        exact hs.2.2.2.2.2.1
    rw [hz]; norm_num
  · exact (fiveInd_L0_strict_of_three_mem hS (by decide)).trans_le
      (fiveInd_singleLayering_le_composite hS)
  · rw [fiveInd_rateSum_subset, compositeRateBound_def, fiveInd_sumNodeJoint_subset]
    have hle : condEntropyRVBits fiveIndJointPMF (xySubRV {1, 2})
        (fun ω ↦ (xySubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω)) ≤
        Real.logb 2 (Fintype.card (Fin 4 × Fin 2)) := by
      let r3y : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5), 2}} :=
        ⟨fiveIndR3, Finset.mem_sdiff.mpr ⟨fiveIndR3.2, by decide⟩⟩
      let f : (Fin 4 × Fin 2) × ((∀ i : ↥(relayNodes 5 \ {(1 : Fin 5), 2}), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5), 2}},
            fiveIndWYhat i.1.1)) × fiveIndWY (destNode 5 fiveIndHd) →
          (∀ i : ↥({(1 : Fin 5), 2} : Finset (Fin 5)), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ ({(1 : Fin 5), 2} : Finset (Fin 5))},
            fiveIndWYhat i.1.1) :=
        fun t ↦ (fun i ↦ if hi1 : i.1 = 1 then
            ⟨((t.2.2.val / 16) * 2 + t.1.2.val), by
              have hdv : (destNode 5 fiveIndHd).val = 4 := destNode_val 5 fiveIndHd
              have hylt : t.2.2.val < 64 := lt_of_lt_of_eq t.2.2.isLt (by rw [hdv]; norm_num)
              simp [hi1]; omega⟩
          else Fin.cast (by
            have hi2 : i.1 = 2 := by
              have hm := i.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h <;> simp_all
            simp [hi2, r3y]) (t.2.1.2 r3y),
          fun j ↦ if hj1 : j.1.1 = 1 then Fin.cast (by simp [hj1]) t.1.1
          else Fin.cast (by
            have hj2 : j.1.1 = 2 := by
              have hm := j.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h <;> simp_all
            simp [hj2]) t.1.2)
      refine condEntropy_le_logb_card_of_support_factor fiveIndJointPMF _ _
        (fun ω ↦ (ω.2.2 fiveIndR1, ω.2.2 fiveIndR2)) f fun ω hω ↦ ?_
      have hs := fiveIndJointPMF_support_eq ω hω
      have hdv : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
        congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext (destNode_val 5 fiveIndHd))
      refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
      · rcases Finset.mem_insert.mp hi with rfl | hi2
        · apply Fin.ext
          simp only [xySubRV_apply, xSubRV_apply, yDestRV_apply, f, ↓reduceDIte]
          rw [hdv, hs.2.2.2.1, hs.2.2.2.2.2.1]
          have h3lt : (ω.1 3).val < 16 := (ω.1 3).isLt; omega
        · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
          apply Fin.ext
          simp only [xySubRV_apply, xSubRV_apply, yhatSubRV_apply, f]
          split_ifs with h1
          · exact False.elim (by simp at h1)
          · exact hs.2.2.2.2.2.2.symm
      · rcases Finset.mem_insert.mp hj with hj1 | hj2
        · obtain rfl : j = fiveIndR1 := Subtype.ext hj1
          apply Fin.ext; simp [xySubRV_apply, yhatSubRV_apply, f]
        · obtain rfl : j = fiveIndR2 := Subtype.ext (Finset.mem_singleton.mp hj2)
          apply Fin.ext; simp [xySubRV_apply, yhatSubRV_apply, f]
    have hc : Fintype.card (Fin 4 × Fin 2) = 2 ^ 3 := by norm_num
    rw [hc, logb_two_pow_nat] at hle; norm_num at hle ⊢; linarith
  · exact (fiveInd_L0_strict_of_three_mem hS (by decide)).trans_le
      (fiveInd_singleLayering_le_composite hS)
  · exact (fiveInd_L0_strict_of_three_mem hS (by decide)).trans_le
      (fiveInd_singleLayering_le_composite hS)
  · exact (fiveInd_L0_strict_of_three_mem hS (by rw [relayNodes_fiveInd_eq]; decide)).trans_le
      (fiveInd_singleLayering_le_composite hS)

private lemma condEntropy_fiveSplitB_le_xSub_one {β : Type*} [Fintype β] (V : FiveIndΩ → β) :
    condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1)) V ≤
      condEntropyRVBits fiveIndJointPMF (xSubRV {1}) V := by
  have h1 : condEntropyRVBits fiveIndJointPMF (xSubRV {1}) V =
      condEntropyRVBits fiveIndJointPMF (fun ω ↦ (fiveSplitA (ω.1 1), fiveSplitB (ω.1 1))) V :=
    condEntropyRVBits_equiv_left fiveIndJointPMF
      ((piFinsetSingletonEquiv 1).trans fiveABEquiv)
      (xSubRV {1}) (fun ω ↦ (fiveSplitA (ω.1 1), fiveSplitB (ω.1 1)))
      (fun ω ↦ by simp [piFinsetSingletonEquiv_apply, xSubRV_apply, fiveABEquiv]) V
  rw [h1, condEntropyRVBits_prod_left]
  linarith [condEntropyRVBits_nonneg fiveIndJointPMF (fun ω ↦ fiveSplitA (ω.1 1))
    (fun ω ↦ (fiveSplitB (ω.1 1), V ω))]

lemma fiveInd_l0_x_one :
    condEntropyRVBits fiveIndJointPMF (xSubRV {1})
      (fun ω ↦ (xSubRV (relayNodes 5 \ {1}) ω, yDestRV fiveIndHd ω)) = 1 := by
  have hle := fiveInd_condEntropy_xSub_le (S := {1}) (by rw [relayNodes_fiveInd_eq]; decide)
  simp only [Finset.mem_singleton, ↓reduceIte] at hle
  simp only [show ¬((2 : Fin 5) = 1) by decide, ↓reduceIte, add_zero] at hle
  have hdv : (destNode 5 fiveIndHd).val = 4 := destNode_val 5 fiveIndHd
  let f : (fiveIndWX 0 × Fin 4 × fiveIndWX 2 × fiveIndWX 3) →
      (∀ i : ↥(relayNodes 5 \ {(1 : Fin 5)}), fiveIndWX i.1) ×
        fiveIndWY (destNode 5 fiveIndHd) :=
    fun t ↦ (fun i ↦
      if hi2 : i.1 = 2 then Fin.cast (by simp [hi2]) t.2.2.1
      else Fin.cast (by
        have hi3 : i.1 = 3 := by
          have hm : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
            simpa [relayNodes_fiveInd_eq] using (Finset.mem_sdiff.mp i.2).1
          have hne := (Finset.mem_sdiff.mp i.2).2
          rcases hm with h | h | h
          · exact False.elim (hne (by simp [h]))
          · exact False.elim (hi2 h)
          · exact h
        simp [hi3]) t.2.2.2,
      Fin.cast (by rw [hdv]; norm_num) (⟨t.2.1.val * 16 + t.2.2.2.val, by
        have h3 : t.2.2.2.val < 16 := lt_of_lt_of_eq t.2.2.2.isLt (by norm_num)
        omega⟩ : Fin 64))
  have hB : condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
      (fun ω ↦ (xSubRV (relayNodes 5 \ {1}) ω, yDestRV fiveIndHd ω)) = 1 := by
    refine fiveInd_condEntropy_B_of_factor _ f fun ω hω ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) ?_
    · have hm : i = 1 ∨ i = 2 ∨ i = 3 := by
        simpa [relayNodes_fiveInd_eq] using (Finset.mem_sdiff.mp hi).1
      have hne := (Finset.mem_sdiff.mp hi).2
      rcases hm with rfl | rfl | rfl
      · exact False.elim (hne (by simp))
      · apply Fin.ext; simp [xSubRV_apply, f]
      · apply Fin.ext; simp [xSubRV_apply, f]
    · have hdvω : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
        congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext hdv)
      apply Fin.ext; simp only [yDestRV_apply, f, Fin.val_cast]
      rw [hdvω, (fiveIndJointPMF_support_eq ω hω).2.2.2.1]; rfl
  linarith [condEntropy_fiveSplitB_le_xSub_one
    (fun ω ↦ (xSubRV (relayNodes 5 \ {1}) ω, yDestRV fiveIndHd ω))]

private lemma fiveInd_condEntropy_yhat1_eq {β : Type*} [Fintype β] (V : FiveIndΩ → β)
    (f : (fiveIndWX 1 × fiveIndWX 2 × fiveIndWX 3) → β)
    (hsupp : ∀ ω, fiveIndJointPMF ω ≠ 0 → V ω = f (ω.1 1, ω.1 2, ω.1 3)) :
    condEntropyRVBits fiveIndJointPMF (yhatSubRV {1}) V = 2 := by
  let e : (∀ i : {i : relayNodes 5 // i.1 ∈ ({(1 : Fin 5)} : Finset (Fin 5))},
      fiveIndWYhat i.1.1) ≃ fiveIndWX 0 :=
    { toFun g := g ⟨fiveIndR1, Finset.mem_singleton_self _⟩
      invFun x j := by
        obtain rfl : j = ⟨fiveIndR1, Finset.mem_singleton_self _⟩ :=
          Subtype.ext (Subtype.ext (Finset.mem_singleton.mp j.2))
        exact x
      left_inv g := funext fun j ↦ by
        obtain rfl : j = ⟨fiveIndR1, Finset.mem_singleton_self _⟩ :=
          Subtype.ext (Subtype.ext (Finset.mem_singleton.mp j.2))
        rfl
      right_inv _ := rfl }
  rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF e (yhatSubRV {1}) (fun ω ↦ ω.1 0)
    V (fun ω hω ↦ Fin.ext (by
      simp only [e, Equiv.coe_fn_mk, yhatSubRV_apply]
      exact (fiveIndJointPMF_support_eq ω hω).2.2.2.2.1))]
  exact fiveInd_condEntropy_x0_of_factor V f hsupp

lemma fiveInd_l0_yhat_one :
    condEntropyRVBits fiveIndJointPMF (yhatSubRV {1})
      (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ {1}) ω,
        yDestRV fiveIndHd ω)) = 2 := by
  have hdv : (destNode 5 fiveIndHd).val = 4 := destNode_val 5 fiveIndHd
  let f : (fiveIndWX 1 × fiveIndWX 2 × fiveIndWX 3) →
      (∀ i : ↥(relayNodes 5), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5)}}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 fiveIndHd) :=
    fun t ↦ (fun i ↦
      if hi1 : i.1 = 1 then Fin.cast (by simp [hi1]) t.1
      else if hi2 : i.1 = 2 then Fin.cast (by simp [hi2]) t.2.1
      else Fin.cast (by
        have hi3 : i.1 = 3 := by
          have hm : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
            simpa [relayNodes_fiveInd_eq] using i.2
          rcases hm with h | h | h
          · exact False.elim (hi1 h)
          · exact False.elim (hi2 h)
          · exact h
        simp [hi3]) t.2.2,
      fun j ↦ if hj2 : j.1 = fiveIndR2 then ⟨t.1.val % 2, by simp [hj2, fiveIndR2]; omega⟩
      else Fin.cast (by
        have hj3 : j.1 = fiveIndR3 := by
          rcases fiveInd_relay_cases j.1 with h | h | h
          · exact False.elim ((Finset.mem_sdiff.mp j.2).2 (by simp [h, fiveIndR1]))
          · exact False.elim (hj2 h)
          · exact h
        simp [hj3, fiveIndR3]) t.2.1,
      Fin.cast (by rw [hdv]; norm_num) (⟨(t.1.val / 2) * 16 + t.2.2.val, by
        have h1 : t.1.val < 8 := lt_of_lt_of_eq t.1.isLt (by norm_num)
        have h3 : t.2.2.val < 16 := lt_of_lt_of_eq t.2.2.isLt (by norm_num)
        omega⟩ : Fin 64))
  refine fiveInd_condEntropy_yhat1_eq _ f fun ω hω ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_)
    (Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_)
  · have hm : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [relayNodes_fiveInd_eq] using hi
    rcases hm with rfl | rfl | rfl <;> apply Fin.ext <;> simp [xSubRV_apply, f]
  · rcases fiveInd_relay_cases j with rfl | rfl | rfl
    · exact False.elim ((Finset.mem_sdiff.mp hj).2 (by simp))
    · apply Fin.ext
      simp [yhatSubRV_apply, f, fiveIndR2, (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.1]
    · apply Fin.ext
      simp [yhatSubRV_apply, f, fiveIndR3, (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.2]
  · have hdvω : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
      congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext hdv)
    apply Fin.ext; simp only [yDestRV_apply, f, Fin.val_cast]
    rw [hdvω, (fiveIndJointPMF_support_eq ω hω).2.2.2.1]

/-- Layer conditional entropies of `singleLayering 5 fiveIndHd` at `{1}` for `l = 0, 1`. -/
lemma fiveInd_L0_lce_one :
    let L0 := singleLayering 5 fiveIndHd
    layerCondEntropy L0.three_le fiveIndJointPMF (L0.activeSet {1}) (L0.condSet {1}) 0 = 1 ∧
    layerCondEntropy L0.three_le fiveIndJointPMF (L0.activeSet {1}) (L0.condSet {1}) 1 = 2 := by
  have hS : ({(1 : Fin 5)} : Finset (Fin 5)) ⊆ relayNodes 5 := by
    rw [relayNodes_fiveInd_eq]; decide
  exact ⟨(fiveInd_singleLayering_lce_terms hS).1.trans fiveInd_l0_x_one,
    (fiveInd_singleLayering_lce_terms hS).2.trans fiveInd_l0_yhat_one⟩

private lemma fiveInd_isViolating_one_two_L0 :
    IsViolatingSet fiveIndJointPMF (singleLayering 5 fiveIndHd) fiveIndRhat {1, 2} := by
  have hS : ({(1 : Fin 5), 2} : Finset (Fin 5)) ⊆ relayNodes 5 := by
    rw [relayNodes_fiveInd_eq]; decide
  rw [isViolatingSet_def]
  refine ⟨hS, by decide, ?_⟩
  rw [fiveInd_singleLayering_bound_sub hS, fiveInd_sumNodeJoint_subset, fiveInd_rateSum_subset]
  have hdv : (destNode 5 fiveIndHd).val = 4 := destNode_val 5 fiveIndHd
  have hx12 : (4 : ℝ) ≤ condEntropyRVBits fiveIndJointPMF (xSubRV {1, 2})
      (fun ω ↦ (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω)) := by
    let e12 : (∀ i : ↥({(1 : Fin 5), 2} : Finset (Fin 5)), fiveIndWX i.1) ≃
        fiveIndWX 1 × fiveIndWX 2 :=
      { toFun g := (g ⟨1, by decide⟩, g ⟨2, by decide⟩)
        invFun t i := if hi1 : i.1 = 1 then fiveWXCast hi1.symm t.1
          else fiveWXCast (by
            have hm := i.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> simp_all : 2 = i.1) t.2
        left_inv g := funext fun ⟨v, hv⟩ ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv2
          · apply Fin.ext; simp [fiveWXCast]
          · obtain rfl : v = 2 := Finset.mem_singleton.mp hv2
            apply Fin.ext; simp [fiveWXCast]
        right_inv _ := Prod.ext (by apply Fin.ext; simp [fiveWXCast])
          (by apply Fin.ext; simp [fiveWXCast]) }
    rw [condEntropyRVBits_equiv_left fiveIndJointPMF e12 (xSubRV {1, 2})
      (fun ω ↦ (ω.1 1, ω.1 2)) (fun _ ↦ by simp [e12, xSubRV_apply]), condEntropyRVBits_prod_left]
    let f2 : (fiveIndWX 0 × fiveIndWX 1 × fiveIndWX 3) →
        (∀ i : ↥(relayNodes 5 \ {(1 : Fin 5), 2}), fiveIndWX i.1) ×
          fiveIndWY (destNode 5 fiveIndHd) :=
      fun t ↦ (fun i ↦ Fin.cast (by
          have hi3 : i.1 = 3 := by
            have hm : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
              simpa [relayNodes_fiveInd_eq] using (Finset.mem_sdiff.mp i.2).1
            have hne := (Finset.mem_sdiff.mp i.2).2
            rcases hm with h | h | h
            · exact False.elim (hne (by simp [h]))
            · exact False.elim (hne (by simp [h]))
            · exact h
          simp [hi3]) t.2.2,
        Fin.cast (by rw [hdv]; norm_num) (⟨(t.2.1.val / 2) * 16 + t.2.2.val, by
          have h1 : t.2.1.val < 8 := lt_of_lt_of_eq t.2.1.isLt (by norm_num)
          have h3 : t.2.2.val < 16 := lt_of_lt_of_eq t.2.2.isLt (by norm_num)
          omega⟩ : Fin 64))
    have h2 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 2)
        (fun ω ↦ (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω)) = 3 := by
      refine fiveInd_condEntropy_x2_of_factor _ f2 fun ω hω ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) ?_
      · have hi3 : i = 3 := by
          have hm : i = 1 ∨ i = 2 ∨ i = 3 := by
            simpa [relayNodes_fiveInd_eq] using (Finset.mem_sdiff.mp hi).1
          have hne := (Finset.mem_sdiff.mp hi).2
          rcases hm with rfl | rfl | rfl
          · exact False.elim (hne (by simp))
          · exact False.elim (hne (by simp))
          · rfl
        subst hi3; apply Fin.ext; simp [xSubRV_apply, f2]
      · have hdvω : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
          congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext hdv)
        apply Fin.ext; simp only [yDestRV_apply, f2, Fin.val_cast]
        rw [hdvω, (fiveIndJointPMF_support_eq ω hω).2.2.2.1]
    have h1B : 1 ≤ condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 1)
        (fun ω ↦ (ω.1 2, (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω))) := by
      have hsub : condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
          (fun ω ↦ (ω.1 2, (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω))) ≤
          condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.1 1)
            (fun ω ↦ (ω.1 2, (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω))) := by
        rw [condEntropyRVBits_equiv_left fiveIndJointPMF fiveABEquiv (fun ω ↦ ω.1 1)
          (fun ω ↦ (fiveSplitA (ω.1 1), fiveSplitB (ω.1 1))) (fun _ ↦ rfl),
          condEntropyRVBits_prod_left]
        linarith [condEntropyRVBits_nonneg fiveIndJointPMF (fun ω ↦ fiveSplitA (ω.1 1))
          (fun ω ↦ (fiveSplitB (ω.1 1),
            (ω.1 2, (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω))))]
      let fB : (fiveIndWX 0 × Fin 4 × fiveIndWX 2 × fiveIndWX 3) →
          fiveIndWX 2 × (∀ i : ↥(relayNodes 5 \ {(1 : Fin 5), 2}), fiveIndWX i.1) ×
            fiveIndWY (destNode 5 fiveIndHd) :=
        fun t ↦ (t.2.2.1, fun i ↦ Fin.cast (by
            have hi3 : i.1 = 3 := by
              have hm : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
                simpa [relayNodes_fiveInd_eq] using (Finset.mem_sdiff.mp i.2).1
              have hne := (Finset.mem_sdiff.mp i.2).2
              rcases hm with h | h | h
              · exact False.elim (hne (by simp [h]))
              · exact False.elim (hne (by simp [h]))
              · exact h
            simp [hi3]) t.2.2.2,
          Fin.cast (by rw [hdv]; norm_num) (⟨t.2.1.val * 16 + t.2.2.2.val, by
            have h3 : t.2.2.2.val < 16 := lt_of_lt_of_eq t.2.2.2.isLt (by norm_num)
            omega⟩ : Fin 64))
      have hBeq : condEntropyRVBits fiveIndJointPMF (fun ω ↦ fiveSplitB (ω.1 1))
          (fun ω ↦ (ω.1 2, (xSubRV (relayNodes 5 \ {1, 2}) ω, yDestRV fiveIndHd ω))) = 1 := by
        refine fiveInd_condEntropy_B_of_factor _ fB fun ω hω ↦
          Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) ?_)
        · have hi3 : i = 3 := by
            have hm : i = 1 ∨ i = 2 ∨ i = 3 := by
              simpa [relayNodes_fiveInd_eq] using (Finset.mem_sdiff.mp hi).1
            have hne := (Finset.mem_sdiff.mp hi).2
            rcases hm with rfl | rfl | rfl
            · exact False.elim (hne (by simp))
            · exact False.elim (hne (by simp))
            · rfl
          subst hi3; apply Fin.ext; simp [xSubRV_apply, fB]
        · have hdvω : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
            congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext hdv)
          apply Fin.ext; simp only [yDestRV_apply, fB, Fin.val_cast]
          rw [hdvω, (fiveIndJointPMF_support_eq ω hω).2.2.2.1]; rfl
      linarith
    linarith
  have hy12 : (2 : ℝ) ≤ condEntropyRVBits fiveIndJointPMF (yhatSubRV {1, 2})
      (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ {1, 2}) ω,
        yDestRV fiveIndHd ω)) := by
    let ey12 : (∀ j : {j : relayNodes 5 // j.1 ∈ ({(1 : Fin 5), 2} : Finset (Fin 5))},
        fiveIndWYhat j.1.1) ≃ fiveIndWYhat 1 × fiveIndWYhat 2 :=
      { toFun g := (g ⟨fiveIndR1, by decide⟩, g ⟨fiveIndR2, by decide⟩)
        invFun t j := if hj1 : j.1 = fiveIndR1 then
            fiveWYhatCast (congrArg Subtype.val hj1).symm t.1
          else fiveWYhatCast (by
            rcases fiveInd_relay_cases j.1 with h | h | h
            · exact False.elim (hj1 h)
            · simp [h, fiveIndR2]
            · have hm := j.2; simp only [Finset.mem_insert, Finset.mem_singleton, h] at hm
              exact False.elim (by simp at hm) : 2 = j.1.1) t.2
        left_inv g := funext fun ⟨j, hj⟩ ↦ by
          rcases fiveInd_relay_cases j with rfl | rfl | rfl
          · apply Fin.ext; simp [fiveWYhatCast]
          · apply Fin.ext; simp [fiveWYhatCast, fiveIndR1, fiveIndR2]
          · simp at hj
        right_inv _ := Prod.ext (by apply Fin.ext; simp [fiveWYhatCast])
          (by apply Fin.ext; simp [fiveWYhatCast, fiveIndR1, fiveIndR2]) }
    rw [condEntropyRVBits_equiv_left fiveIndJointPMF (ey12.trans (Equiv.prodComm _ _))
      (yhatSubRV {1, 2}) (fun ω ↦ (ω.2.2 fiveIndR2, ω.2.2 fiveIndR1))
      (fun _ ↦ by simp [ey12, yhatSubRV_apply]), condEntropyRVBits_prod_left]
    let fY : (fiveIndWX 1 × fiveIndWX 2 × fiveIndWX 3) →
        (∀ i : ↥(relayNodes 5), fiveIndWX i.1) ×
          (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5), 2}},
            fiveIndWYhat i.1.1) ×
          fiveIndWY (destNode 5 fiveIndHd) :=
      fun t ↦ (fun i ↦
        if hi1 : i.1 = 1 then Fin.cast (by simp [hi1]) t.1
        else if hi2 : i.1 = 2 then Fin.cast (by simp [hi2]) t.2.1
        else Fin.cast (by
          have hi3 : i.1 = 3 := by
            have hm : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
              simpa [relayNodes_fiveInd_eq] using i.2
            rcases hm with h | h | h
            · exact False.elim (hi1 h)
            · exact False.elim (hi2 h)
            · exact h
          simp [hi3]) t.2.2,
        fun j ↦ Fin.cast (by
          rcases fiveInd_relay_cases j.1 with h | h | h
          · exact False.elim ((Finset.mem_sdiff.mp j.2).2 (by simp [h, fiveIndR1]))
          · exact False.elim ((Finset.mem_sdiff.mp j.2).2 (by simp [h, fiveIndR2]))
          · simp [h, fiveIndR3]) t.2.1,
        Fin.cast (by rw [hdv]; norm_num) (⟨(t.1.val / 2) * 16 + t.2.2.val, by
          have h1 : t.1.val < 8 := lt_of_lt_of_eq t.1.isLt (by norm_num)
          have h3 : t.2.2.val < 16 := lt_of_lt_of_eq t.2.2.isLt (by norm_num)
          omega⟩ : Fin 64))
    have hY1 : condEntropyRVBits fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR1)
        (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ {1, 2}) ω,
          yDestRV fiveIndHd ω)) = 2 := by
      rw [condEntropyRVBits_eq_of_support_left_equiv fiveIndJointPMF (Equiv.refl _)
        (fun ω ↦ ω.2.2 fiveIndR1) (fun ω ↦ ω.1 0) _
        (fun ω hω ↦ Fin.ext (fiveIndJointPMF_support_eq ω hω).2.2.2.2.1)]
      refine fiveInd_condEntropy_x0_of_factor _ fY fun ω hω ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_)
        (Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_)
      · have hm : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [relayNodes_fiveInd_eq] using hi
        rcases hm with rfl | rfl | rfl <;> apply Fin.ext <;> simp [xSubRV_apply, fY]
      · obtain rfl : j = fiveIndR3 := by
          rcases fiveInd_relay_cases j with rfl | rfl | rfl
          · exact False.elim ((Finset.mem_sdiff.mp hj).2 (by simp))
          · exact False.elim ((Finset.mem_sdiff.mp hj).2 (by simp))
          · rfl
        apply Fin.ext
        simp [yhatSubRV_apply, fY, (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.2]
      · have hdvω : (ω.2.1 (destNode 5 fiveIndHd)).val = (ω.2.1 4).val :=
          congrArg (fun j : Fin 5 ↦ (ω.2.1 j).val) (Fin.ext hdv)
        apply Fin.ext; simp only [yDestRV_apply, fY, Fin.val_cast]
        rw [hdvω, (fiveIndJointPMF_support_eq ω hω).2.2.2.1]
    linarith [condEntropyRVBits_nonneg fiveIndJointPMF (fun ω ↦ ω.2.2 fiveIndR2)
      (fun ω ↦ (ω.2.2 fiveIndR1, (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ {1, 2}) ω,
        yDestRV fiveIndHd ω)))]
  simp only [yDestRV_apply] at hx12 hy12
  norm_num; linarith

/-- `{1, 2}` is a maximal violating set of `singleLayering 5 fiveIndHd` at
`(fiveIndJointPMF, fiveIndRhat)`. -/
theorem fiveInd_isMaximalViolating_L0 :
    IsMaximalViolatingSet fiveIndJointPMF (singleLayering 5 fiveIndHd) fiveIndRhat {1, 2} := by
  rw [isMaximalViolatingSet_def]
  refine ⟨fiveInd_isViolating_one_two_L0, fun T hss hTviol ↦ ?_⟩
  rw [isViolatingSet_def] at hTviol
  have hTsub : T ⊆ relayNodes 5 := hTviol.1
  have h3T : (3 : Fin 5) ∈ T := by
    by_contra h3
    apply hss.not_subset
    intro x hxT
    have hm := hTsub hxT; rw [relayNodes_fiveInd_eq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · decide
    · decide
    · exact False.elim (h3 hxT)
  linarith [fiveInd_L0_strict_of_three_mem hTsub h3T, hTviol.2.2]

end FiveNodeCompositeAndL0

end Papers.arxiv_2209_10017

