module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Winter, "Poset Ramsey number
   $R(P,Q_n)$. I. Complete multipartite posets", arXiv:2204.03010,
   https://arxiv.org/abs/2204.03010. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PosetGluing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2204_03010.SpindleDefs

import PaperLib.Combinatorics.Ramsey.PosetLowerBound

/-!
# Boolean-Lattice Duality, Complete Multipartite Symmetry, and the $Q_3$ Partition

Duality and structural reductions for Christian Winter, *Poset Ramsey number $R(P, Q_n)$.
I. Complete multipartite posets* (`arXiv:2204.03010v1`):
1. Boolean-lattice complementation duality (`finsetComplOrderIso`), left-argument duality
   invariance (`posetRamsey₂_orderDual_left`), and order duals for complete multipartite posets
   (`CompleteMultipartitePoset.orderDualOrderIso`) and spindles (`SpindlePoset.orderDualOrderIso`).
2. Chain formula (`posetRamsey₂_completeMultipartitePoset_ones`), Sperner threshold `spernerAlpha`
   and antichain bounds (`posetRamsey₂_completeMultipartitePoset_singleton_bounds`), non-trivial
   reduction and $n + n / (15 \log_2 n)$ lower bound (`le_posetRamsey₂_of_isNontrivial`,
   `add_div_logb_le_posetRamsey₂_of_isNontrivial`), $K_{1, 2} \hookrightarrow_o Q_3$ lower-bound
   chain (`add_div_logb_le_posetRamsey₂_one_two_le_finset_fin_three`), and the $Q_3$ partition into
   $K_{1, 3}$ and $K_{3, 1}$ (`finsetFinThreeLowerEmb`, `finsetFinThreeUpperEmb`).

## Source correspondence
- `Ramsey_multipartite-preprint.tex` §1 (p. 3, lines 212–219) &
  §4 (p. 8, lines 494–497). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2204_03010

open Order

/-! ### 1. Boolean-Lattice Duality and Poset Ramsey Reversal Invariance -/

section BooleanDuality

/-- Complementation order isomorphism `(Finset α)ᵒᵈ ≃o Finset α` sending `S` to
`(OrderDual.ofDual S)ᶜ`. -/
def finsetComplOrderIso (α : Type*) [Fintype α] [DecidableEq α] : (Finset α)ᵒᵈ ≃o Finset α where
  toFun S := (OrderDual.ofDual S)ᶜ
  invFun T := OrderDual.toDual Tᶜ
  left_inv S := OrderDual.ofDual.injective (compl_compl (OrderDual.ofDual S))
  right_inv T := compl_compl T
  map_rel_iff' := Finset.compl_subset_compl

theorem finsetComplOrderIso_def (α : Type*) [Fintype α] [DecidableEq α] :
    ⇑(finsetComplOrderIso α) = fun S ↦ (OrderDual.ofDual S)ᶜ := by rfl

@[simp, grind =] theorem finsetComplOrderIso_apply {α : Type*} [Fintype α] [DecidableEq α]
    (S : (Finset α)ᵒᵈ) : finsetComplOrderIso α S = (OrderDual.ofDual S)ᶜ := by rfl

@[simp, grind =] theorem finsetComplOrderIso_symm_apply {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) : (finsetComplOrderIso α).symm T = OrderDual.toDual Tᶜ := by rfl

private theorem hasMonoPosetCopy_orderDual_finset {α P κ : Type*} [Fintype α] [DecidableEq α]
    [LE P] (χ : Finset α → κ) (c : κ) :
    HasMonoPosetCopy Pᵒᵈ χ c ↔
      HasMonoPosetCopy P (fun S ↦ χ (finsetComplOrderIso α (OrderDual.toDual S))) c := by
  rw [hasMonoPosetCopy_iff, hasMonoPosetCopy_iff]
  refine ⟨fun ⟨f, hf⟩ ↦
      ⟨⟨⟨fun x ↦ finsetComplOrderIso α (OrderDual.toDual (f (OrderDual.toDual x))),
        fun _ _ h ↦ OrderDual.toDual.injective (f.injective (OrderDual.toDual.injective
          ((finsetComplOrderIso α).injective h)))⟩,
        fun {_ _} ↦ (finsetComplOrderIso α).map_rel_iff.trans f.map_rel_iff⟩,
      fun x ↦ by simpa [finsetComplOrderIso_apply] using hf (OrderDual.toDual x)⟩,
    fun ⟨g, hg⟩ ↦
      ⟨⟨⟨fun z ↦ finsetComplOrderIso α (OrderDual.toDual (g (OrderDual.ofDual z))),
        fun _ _ h ↦ OrderDual.ofDual.injective (g.injective (OrderDual.toDual.injective
          ((finsetComplOrderIso α).injective h)))⟩,
        fun {_ _} ↦ (finsetComplOrderIso α).map_rel_iff.trans g.map_rel_iff⟩,
      fun z ↦ hg (OrderDual.ofDual z)⟩⟩

/-- Dualizing both target posets preserves `IsPosetRamsey₂On (Finset α)` via Boolean-lattice
complementation. -/
theorem isPosetRamsey₂On_orderDual_finset {α : Type*} [Finite α] {P Q : Type*} [LE P] [LE Q] :
    IsPosetRamsey₂On (Finset α) Pᵒᵈ Qᵒᵈ ↔ IsPosetRamsey₂On (Finset α) P Q := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [isPosetRamsey₂On_iff, isPosetRamsey₂On_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · let χ' : Finset α → Bool := fun S ↦ χ (finsetComplOrderIso α (OrderDual.toDual S))
    have hfun : (fun S ↦ χ' (finsetComplOrderIso α (OrderDual.toDual S))) = χ := by
      ext S; simp [χ']
    rcases h χ' with hp | hq
    · rw [hasMonoPosetCopy_orderDual_finset, hfun] at hp; exact Or.inl hp
    · rw [hasMonoPosetCopy_orderDual_finset, hfun] at hq; exact Or.inr hq
  · rw [hasMonoPosetCopy_orderDual_finset, hasMonoPosetCopy_orderDual_finset]
    exact h (fun S ↦ χ (finsetComplOrderIso α (OrderDual.toDual S)))

/-- Dualizing the first target poset preserves `IsPosetRamsey₂ N · (Finset (Fin n))` because the
Boolean lattice `Finset (Fin n)` is self-dual. -/
theorem isPosetRamsey₂_orderDual_left {N n : ℕ} {P : Type*} [LE P] :
    IsPosetRamsey₂ N Pᵒᵈ (Finset (Fin n)) ↔ IsPosetRamsey₂ N P (Finset (Fin n)) :=
  (isPosetRamsey₂_congr (OrderIso.refl Pᵒᵈ) (finsetComplOrderIso (Fin n)).symm).trans
    isPosetRamsey₂On_orderDual_finset

/-- Off-diagonal Boolean-lattice poset Ramsey numbers against `Finset (Fin n)` are invariant under
taking the order dual of the first poset:
`posetRamsey₂ Pᵒᵈ (Finset (Fin n)) = posetRamsey₂ P (Finset (Fin n))`. -/
theorem posetRamsey₂_orderDual_left (P : Type*) [LE P] (n : ℕ) :
    posetRamsey₂ Pᵒᵈ (Finset (Fin n)) = posetRamsey₂ P (Finset (Fin n)) := by
  rw [posetRamsey₂_def, posetRamsey₂_def]; congr 1; ext N; exact isPosetRamsey₂_orderDual_left

end BooleanDuality

/-! ### 2. Order Duality for Complete Multipartite Posets and Spindles -/

namespace CompleteMultipartitePoset

/-- Canonical order isomorphism `(CompleteMultipartitePoset t)ᵒᵈ ≃o
CompleteMultipartitePoset (t ∘ Fin.rev)` reversing the layer order via `Fin.rev`. -/
def orderDualOrderIso {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    (CompleteMultipartitePoset t)ᵒᵈ ≃o CompleteMultipartitePoset (t ∘ Fin.rev) where
  toFun z := ⟨(OrderDual.ofDual z).layer.rev,
    (OrderDual.ofDual z).idx.cast (congrArg t (Fin.rev_rev (OrderDual.ofDual z).layer).symm)⟩
  invFun y := OrderDual.toDual ⟨y.layer.rev, y.idx⟩
  left_inv z :=
    OrderDual.ofDual.injective (ext_layer_idx (Fin.rev_rev (OrderDual.ofDual z).layer) rfl)
  right_inv y := ext_layer_idx (Fin.rev_rev y.layer) rfl
  map_rel_iff' {z₁ z₂} := by
    induction z₁ using OrderDual.rec with | toDual x₁ =>
    induction z₂ using OrderDual.rec with | toDual x₂ =>
    change (⟨x₁.layer.rev, x₁.idx.cast _⟩ : CompleteMultipartitePoset (t ∘ Fin.rev)) ≤
      ⟨x₂.layer.rev, x₂.idx.cast _⟩ ↔ x₂ ≤ x₁
    rw [le_iff, le_iff, Fin.rev_lt_rev]
    refine or_congr ⟨fun h ↦ ext_val (congrArg Fin.val (Fin.rev_inj.mp (congrArg layer h))).symm
      (congrArg (fun u : CompleteMultipartitePoset (t ∘ Fin.rev) ↦ u.idx.val) h).symm,
      fun h ↦ by subst h; rfl⟩ Iff.rfl

theorem orderDualOrderIso_def {ℓ : ℕ} (t : Fin ℓ → ℕ) :
    ⇑(orderDualOrderIso t) = fun z ↦ ⟨(OrderDual.ofDual z).layer.rev,
      (OrderDual.ofDual z).idx.cast (congrArg t (Fin.rev_rev (OrderDual.ofDual z).layer).symm)⟩ :=
  by rfl

@[simp, grind =] theorem orderDualOrderIso_apply {ℓ : ℕ} (t : Fin ℓ → ℕ)
    (z : (CompleteMultipartitePoset t)ᵒᵈ) :
    orderDualOrderIso t z = ⟨(OrderDual.ofDual z).layer.rev,
      (OrderDual.ofDual z).idx.cast (congrArg t (Fin.rev_rev (OrderDual.ofDual z).layer).symm)⟩ :=
  by rfl

@[simp, grind =] theorem orderDualOrderIso_symm_apply {ℓ : ℕ} (t : Fin ℓ → ℕ)
    (y : CompleteMultipartitePoset (t ∘ Fin.rev)) :
    (orderDualOrderIso t).symm y = OrderDual.toDual ⟨y.layer.rev, y.idx⟩ := by rfl

end CompleteMultipartitePoset

namespace SpindlePoset

private theorem spindleSizes_rev_layer (r s t : ℕ) (i : Fin (r + 1 + t)) :
    spindleSizes t s r ⟨r + 1 + t - (i.val + 1), by omega⟩ = spindleSizes r s t i := by
  have hi := i.isLt
  rcases lt_trichotomy i.val r with hlt | heq | hgt
  · exact (spindleSizes_of_gt (by dsimp; omega)).trans (spindleSizes_of_lt hlt).symm
  · exact (spindleSizes_of_eq (by dsimp; omega)).trans (spindleSizes_of_eq heq).symm
  · exact (spindleSizes_of_lt (by dsimp; omega)).trans (spindleSizes_of_gt hgt).symm

/-- Canonical order isomorphism `(SpindlePoset r s t)ᵒᵈ ≃o SpindlePoset t s r` swapping and
reversing the bottom `r`-chain and top `t`-chain while fixing the middle `s`-antichain. -/
def orderDualOrderIso (r s t : ℕ) : (SpindlePoset r s t)ᵒᵈ ≃o SpindlePoset t s r where
  toFun z := ⟨⟨r + 1 + t - ((OrderDual.ofDual z).layer.val + 1), by omega⟩,
    (OrderDual.ofDual z).idx.cast (spindleSizes_rev_layer r s t (OrderDual.ofDual z).layer).symm⟩
  invFun y := OrderDual.toDual ⟨⟨t + 1 + r - (y.layer.val + 1), by omega⟩,
    y.idx.cast (spindleSizes_rev_layer t s r y.layer).symm⟩
  left_inv z := by
    induction z using OrderDual.rec with | toDual x =>
    apply OrderDual.ofDual.injective; refine ext_val ?_ rfl
    change (⟨t + 1 + r - ((⟨r + 1 + t - (x.layer.val + 1), _⟩ : Fin (t + 1 + r)).val + 1),
      _⟩ : Fin (r + 1 + t)).val = x.layer.val
    dsimp; have := x.layer.isLt; omega
  right_inv y := by
    refine ext_val ?_ rfl
    change (⟨r + 1 + t - ((⟨t + 1 + r - (y.layer.val + 1), _⟩ : Fin (r + 1 + t)).val + 1),
      _⟩ : Fin (t + 1 + r)).val = y.layer.val
    dsimp; have := y.layer.isLt; omega
  map_rel_iff' {z₁ z₂} := by
    induction z₁ using OrderDual.rec with | toDual x₁ =>
    induction z₂ using OrderDual.rec with | toDual x₂ =>
    change _ ≤ _ ↔ x₂ ≤ x₁
    rw [le_iff, le_iff]
    have h1 := x₁.layer.isLt; have h2 := x₂.layer.isLt
    refine ⟨fun h ↦ h.elim (fun e ↦ Or.inl (ext_val ?_ ?_)) (fun hlt ↦ Or.inr ?_),
      fun h ↦ h.elim (fun e ↦ Or.inl (ext_val ?_ ?_)) (fun hlt ↦ Or.inr ?_)⟩
    · have hv := congrArg (fun u : SpindlePoset t s r ↦ u.layer.val) e
      change r + 1 + t - (x₁.layer.val + 1) = r + 1 + t - (x₂.layer.val + 1) at hv; omega
    · exact (congrArg (fun u : SpindlePoset t s r ↦ u.idx.val) e).symm
    · have hv := Fin.lt_def.mp hlt
      exact Fin.lt_def.mpr (by
        change r + 1 + t - (x₁.layer.val + 1) < r + 1 + t - (x₂.layer.val + 1) at hv; omega)
    · have hv := congrArg (fun u : SpindlePoset r s t ↦ u.layer.val) e
      change r + 1 + t - (x₁.layer.val + 1) = r + 1 + t - (x₂.layer.val + 1); omega
    · exact (congrArg (fun u : SpindlePoset r s t ↦ u.idx.val) e).symm
    · have hv := Fin.lt_def.mp hlt
      exact Fin.lt_def.mpr (by
        change r + 1 + t - (x₁.layer.val + 1) < r + 1 + t - (x₂.layer.val + 1); omega)

@[simp, grind =] theorem orderDualOrderIso_toDual_botChain (r s t : ℕ) (i : Fin r) :
    orderDualOrderIso r s t (OrderDual.toDual (botChain i)) = topChain i.rev := by
  refine ext_val ?_ (by change (botChain i : SpindlePoset r s t).idx.val = _; simp)
  change r + 1 + t - ((botChain i : SpindlePoset r s t).layer.val + 1) = _
  simp; have := i.isLt; omega

@[simp, grind =] theorem orderDualOrderIso_toDual_mid (r s t : ℕ) (j : Fin s) :
    orderDualOrderIso r s t (OrderDual.toDual (mid j)) = mid j := by
  refine ext_val ?_ (by change (mid j : SpindlePoset r s t).idx.val = _; simp)
  change r + 1 + t - ((mid j : SpindlePoset r s t).layer.val + 1) = _; simp

@[simp, grind =] theorem orderDualOrderIso_toDual_topChain (r s t : ℕ) (k : Fin t) :
    orderDualOrderIso r s t (OrderDual.toDual (topChain k)) = botChain k.rev := by
  refine ext_val ?_ (by change (topChain k : SpindlePoset r s t).idx.val = _; simp)
  change r + 1 + t - ((topChain k : SpindlePoset r s t).layer.val + 1) = _
  simp; have := k.isLt; omega

@[simp, grind =] theorem orderDualOrderIso_symm_botChain (r s t : ℕ) (k : Fin t) :
    (orderDualOrderIso r s t).symm (botChain k) = OrderDual.toDual (topChain k.rev) :=
  (orderDualOrderIso r s t).injective (by simp [Fin.rev_rev])

@[simp, grind =] theorem orderDualOrderIso_symm_mid (r s t : ℕ) (j : Fin s) :
    (orderDualOrderIso r s t).symm (mid j) = OrderDual.toDual (mid j) :=
  (orderDualOrderIso r s t).injective (by simp)

@[simp, grind =] theorem orderDualOrderIso_symm_topChain (r s t : ℕ) (i : Fin r) :
    (orderDualOrderIso r s t).symm (topChain i) = OrderDual.toDual (botChain i.rev) :=
  (orderDualOrderIso r s t).injective (by simp [Fin.rev_rev])

end SpindlePoset

section RamseyDualityConsequences

/-- Reversing the layer-size tuple `t` preserves the off-diagonal poset Ramsey number
$R(K_{t_1, \dots, t_\ell}, Q_n)$. -/
theorem posetRamsey₂_completeMultipartitePoset_rev {ℓ : ℕ} (t : Fin ℓ → ℕ) (n : ℕ) :
    posetRamsey₂ (CompleteMultipartitePoset (t ∘ Fin.rev)) (Finset (Fin n)) =
      posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) :=
  (posetRamsey₂_congr (CompleteMultipartitePoset.orderDualOrderIso t).symm (OrderIso.refl _)).trans
    (posetRamsey₂_orderDual_left (CompleteMultipartitePoset t) n)

/-- Swapping the bottom-chain length `r` and top-chain length `t` of a spindle preserves the
off-diagonal poset Ramsey number $R(S_{t, s, r}, Q_n) = R(S_{r, s, t}, Q_n)$. -/
theorem posetRamsey₂_spindlePoset_swap (r s t n : ℕ) :
    posetRamsey₂ (SpindlePoset t s r) (Finset (Fin n)) =
      posetRamsey₂ (SpindlePoset r s t) (Finset (Fin n)) :=
  (posetRamsey₂_congr (SpindlePoset.orderDualOrderIso r s t).symm (OrderIso.refl _)).trans
    (posetRamsey₂_orderDual_left (SpindlePoset r s t) n)

/-- The `s`-fan $F_s$ and the `s`-fork (co-fan) $V_s$ have equal off-diagonal poset Ramsey
numbers against `Finset (Fin n)`. -/
theorem posetRamsey₂_fanPoset_eq_coFanPoset (s n : ℕ) :
    posetRamsey₂ (FanPoset s) (Finset (Fin n)) =
      posetRamsey₂ (CoFanPoset s) (Finset (Fin n)) :=
  (posetRamsey₂_orderDual_left (FanPoset s) n).symm.trans
    (posetRamsey₂_congr (CoFanPoset.orderIsoFanPosetDual s).symm (OrderIso.refl _))

/-- Complete bipartite reversal symmetry $R(K_{s, 1}, Q_n) = R(K_{1, s}, Q_n)$ against the
`n`-dimensional Boolean lattice. -/
theorem posetRamsey₂_completeMultipartitePoset_pair_comm (s n : ℕ) :
    posetRamsey₂ (CompleteMultipartitePoset ![s, 1]) (Finset (Fin n)) =
      posetRamsey₂ (CompleteMultipartitePoset ![1, s]) (Finset (Fin n)) := by
  rw [posetRamsey₂_congr (CompleteMultipartitePoset.orderIsoFanPoset s) (OrderIso.refl _),
    posetRamsey₂_fanPoset_eq_coFanPoset,
    posetRamsey₂_congr (CompleteMultipartitePoset.orderIsoCoFanPoset s).symm (OrderIso.refl _)]

end RamseyDualityConsequences

/-! ### 3. Trivial vs Non-Trivial Complete Multipartite Posets and the $Q_3$ Partition -/

section TrivialAndNontrivialMultipartite

/-- Exact off-diagonal poset Ramsey number $R(K_{1, \dots, 1}, Q_n) = n + \ell - 1$ when all `ℓ`
layers (`1 ≤ ℓ`) of a complete multipartite poset have size `1`. -/
theorem posetRamsey₂_completeMultipartitePoset_ones {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    posetRamsey₂ (CompleteMultipartitePoset (fun _ : Fin ℓ ↦ 1)) (Finset (Fin n)) = n + ℓ - 1 := by
  rw [posetRamsey₂_congr (CompleteMultipartitePoset.orderIsoFin ℓ) (OrderIso.refl _),
    posetRamsey₂_fin_finset_fin hℓ]

/-- Sperner central-binomial threshold $\alpha(t)$: the smallest natural number `m` such that
$\binom{m}{\lfloor m / 2 \rfloor} \ge t$. -/
noncomputable def spernerAlpha (t : ℕ) : ℕ := sInf {m : ℕ | t ≤ m.choose (m / 2)}

theorem spernerAlpha_def (t : ℕ) :
    spernerAlpha t = sInf {m : ℕ | t ≤ m.choose (m / 2)} := by rfl

private theorem choose_half_mono : Monotone (fun m : ℕ ↦ m.choose (m / 2)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h₁ : 2 * k / 2 = k := by omega
    have h₂ : (2 * k + 1) / 2 = k := by omega
    rw [h₁, h₂]
    cases k with | zero => simp | succ r => rw [Nat.choose_succ_succ]; exact Nat.le_add_left _ _
  · have h₁ : (2 * k + 1) / 2 = k := by omega
    have h₂ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h₁, h₂, Nat.choose_succ_succ]; exact Nat.le_add_right _ _

/-- For every `t : ℕ`, there exists `m : ℕ` with `t ≤ m.choose (m / 2)`. -/
theorem exists_le_choose_half (t : ℕ) : ∃ m : ℕ, t ≤ m.choose (m / 2) := by
  refine ⟨2 * t, ?_⟩
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * k).choose (2 * k / 2) ≤ (2 * k + 1).choose ((2 * k + 1) / 2) :=
      choose_half_mono (Nat.le_succ (2 * k))
    have hd₁ : 2 * k / 2 = k := by omega
    have hd₂ : (2 * k + 1) / 2 = k := by omega
    have hd₃ : 2 * (k + 1) / 2 = k + 1 := by omega
    rw [hd₁] at ih; rw [hd₁, hd₂] at hstep
    have hpos : 1 ≤ (2 * k + 1).choose (k + 1) := Nat.choose_pos (by omega)
    have hsum : (2 * (k + 1)).choose (k + 1) =
        (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
      simpa [Nat.mul_succ] using Nat.choose_succ_succ (2 * k + 1) k
    rw [hd₃, hsum]; omega

/-- Attainment of the Sperner threshold: `t ≤ (spernerAlpha t).choose (spernerAlpha t / 2)`. -/
theorem spernerAlpha_spec (t : ℕ) : t ≤ (spernerAlpha t).choose (spernerAlpha t / 2) :=
  Nat.sInf_mem (s := {m : ℕ | t ≤ m.choose (m / 2)}) (exists_le_choose_half t)

@[simp, grind =] theorem spernerAlpha_le_iff {t m : ℕ} :
    spernerAlpha t ≤ m ↔ t ≤ m.choose (m / 2) :=
  ⟨fun h ↦ (spernerAlpha_spec t).trans (choose_half_mono h), fun h ↦ Nat.sInf_le h⟩

/-- Lower-bound characterization of `spernerAlpha`. -/
theorem le_spernerAlpha_iff {t m : ℕ} :
    m ≤ spernerAlpha t ↔ ∀ k < m, k.choose (k / 2) < t :=
  ⟨fun hm _ hk ↦
     lt_of_not_ge fun htk ↦ Nat.not_lt.mpr hm ((spernerAlpha_le_iff.mpr htk).trans_lt hk),
   fun h ↦ by_contra fun hlt ↦
     Nat.lt_irrefl _ ((h _ (Nat.lt_of_not_ge hlt)).trans_le (spernerAlpha_spec t))⟩

/-- Monotonicity of `spernerAlpha`. -/
theorem spernerAlpha_mono : Monotone spernerAlpha :=
  fun _ _ h ↦ spernerAlpha_le_iff.mpr (h.trans (spernerAlpha_spec _))

@[simp] theorem spernerAlpha_zero : spernerAlpha 0 = 0 :=
  Nat.eq_zero_of_le_zero (spernerAlpha_le_iff.mpr (Nat.zero_le _))

@[simp] theorem spernerAlpha_one : spernerAlpha 1 = 0 :=
  Nat.eq_zero_of_le_zero (spernerAlpha_le_iff.mpr (by decide))

/-- At `t = 2`, `spernerAlpha 2 = 2` since $\binom{1}{0} = 1 < 2 = \binom{2}{1}$. -/
theorem spernerAlpha_two : spernerAlpha 2 = 2 := by
  refine le_antisymm (spernerAlpha_le_iff.mpr (by decide)) (le_spernerAlpha_iff.mpr fun k hk ↦ ?_)
  rcases k with _ | _ | k; exacts [by decide, by decide, by omega]

/-- At `t = 3`, `spernerAlpha 3 = 3` since $\binom{2}{1} = 2 < 3 = \binom{3}{1}$. -/
theorem spernerAlpha_three : spernerAlpha 3 = 3 := by
  refine le_antisymm (spernerAlpha_le_iff.mpr (by decide)) (le_spernerAlpha_iff.mpr fun k hk ↦ ?_)
  rcases k with _ | _ | _ | k; exacts [by decide, by decide, by decide, by omega]

/-- Antichain bounds $n \le R(K_t, Q_n) \le n + \alpha(t)$ for a `1`-partite complete multipartite
poset of size `t ≥ 1` against `Finset (Fin n)`. -/
theorem posetRamsey₂_completeMultipartitePoset_singleton_bounds {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    n ≤ posetRamsey₂ (CompleteMultipartitePoset ![t]) (Finset (Fin n)) ∧
      posetRamsey₂ (CompleteMultipartitePoset ![t]) (Finset (Fin n)) ≤ n + spernerAlpha t := by
  have _ : Nonempty (CompleteMultipartitePoset ![t]) := ⟨⟨0, ⟨0, ht⟩⟩⟩
  refine ⟨le_posetRamsey₂_finset_fin n, ?_⟩
  rw [posetRamsey₂_congr (CompleteMultipartitePoset.orderIsoAntichainPoset t) (OrderIso.refl _)]
  exact posetRamsey₂_antichainPoset_le_add_of_le_choose_half (spernerAlpha_spec t)

/-- Antichain bounds $n \le R(S_{0, s, 0}, Q_n) \le n + \alpha(s)$ for the `(0, s, 0)`-spindle with
`1 ≤ s` against `Finset (Fin n)`. -/
theorem posetRamsey₂_spindlePoset_zero_bounds {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    n ≤ posetRamsey₂ (SpindlePoset 0 s 0) (Finset (Fin n)) ∧
      posetRamsey₂ (SpindlePoset 0 s 0) (Finset (Fin n)) ≤ n + spernerAlpha s := by
  rw [posetRamsey₂_congr ((SpindlePoset.orderIsoAntichainPoset s).trans
    (CompleteMultipartitePoset.orderIsoAntichainPoset s).symm) (OrderIso.refl _)]
  exact posetRamsey₂_completeMultipartitePoset_singleton_bounds hs n

/-- Every non-trivial complete multipartite poset with non-empty layers (`∀ i, 1 ≤ t i`) satisfies
$R(K_{1, 2}, Q_n) \le R(K_{t_1, \dots, t_\ell}, Q_n)$. -/
theorem le_posetRamsey₂_of_isNontrivial {ℓ : ℕ} {t : Fin ℓ → ℕ}
    (ht : CompleteMultipartitePoset.IsNontrivial t) (hpos : ∀ i, 1 ≤ t i) (n : ℕ) :
    posetRamsey₂ (CompleteMultipartitePoset ![1, 2]) (Finset (Fin n)) ≤
      posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) := by
  rcases CompleteMultipartitePoset.nonempty_embedding_one_two_or_two_one ht hpos with h | h
  · obtain ⟨f⟩ := h; exact posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding
  · obtain ⟨f⟩ := h; rw [← posetRamsey₂_completeMultipartitePoset_pair_comm 2 n]
    exact posetRamsey₂_le_of_orderEmbedding f (OrderIso.refl _).toOrderEmbedding

private theorem posetRamsey₂_eq_posetRamseyPair (P Q : Type) [LE P] [LE Q] :
    posetRamsey₂ P Q = posetRamseyPair P Q := by
  rw [posetRamsey₂_comm, posetRamsey₂_eq_posetRamsey_bool, posetRamseyPair_eq_posetRamsey]
  exact @posetRamsey_congr_poset Bool (fun b ↦ Bool.rec Q P b) (fun b ↦ if b then P else Q)
    (fun b ↦ Bool.rec ‹LE Q› ‹LE P› b) inferInstance
    (fun | false => OrderIso.refl Q | true => OrderIso.refl P)

/-- Lower bound $n + \frac{n}{15 \log_2 n} \le R(K_{1, 2}, Q_n)$ for all $n \ge 2$. -/
theorem add_div_logb_le_posetRamsey₂_one_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 (n : ℝ)) ≤
      (posetRamsey₂ (CompleteMultipartitePoset ![1, 2]) (Finset (Fin n)) : ℝ) := by
  have hrew : posetRamsey₂ (CompleteMultipartitePoset ![1, 2]) (Finset (Fin n)) =
      posetRamseyPair (FanPoset 2) (Finset (Fin n)) := by
    rw [← posetRamsey₂_completeMultipartitePoset_pair_comm 2 n,
      posetRamsey₂_congr (CompleteMultipartitePoset.orderIsoFanPoset 2) (OrderIso.refl _),
      posetRamsey₂_eq_posetRamseyPair]
  rw [hrew]
  exact add_div_log_le_posetRamsey_fanPoset_two hn

/-- Lower bound $n + \frac{n}{15 \log_2 n} \le R(K_{t_1, \dots, t_\ell}, Q_n)$ for every
non-trivial complete $\ell$-partite poset with non-empty layers (`∀ i, 1 ≤ t i`) and $n \ge 2$. -/
theorem add_div_logb_le_posetRamsey₂_of_isNontrivial {ℓ : ℕ} {t : Fin ℓ → ℕ}
    (ht : CompleteMultipartitePoset.IsNontrivial t) (hpos : ∀ i, 1 ≤ t i)
    {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 (n : ℝ)) ≤
      (posetRamsey₂ (CompleteMultipartitePoset t) (Finset (Fin n)) : ℝ) :=
  (add_div_logb_le_posetRamsey₂_one_two hn).trans
    (Nat.cast_le.mpr (le_posetRamsey₂_of_isNontrivial ht hpos n))

end TrivialAndNontrivialMultipartite

section CubeThreePartition

private theorem orderIsoCoFanPoset_mk_zero' (s : ℕ) (a : Fin (![1, s] 0)) :
    CompleteMultipartitePoset.orderIsoCoFanPoset s ⟨0, a⟩ = .bot := by
  obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := a.isLt; simp at this; omega)
  exact CompleteMultipartitePoset.orderIsoCoFanPoset_mk_zero s _

private theorem orderIsoFanPoset_mk_one' (s : ℕ) (a : Fin (![s, 1] 1)) :
    CompleteMultipartitePoset.orderIsoFanPoset s ⟨1, a⟩ = .top := by
  obtain rfl : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := a.isLt; simp at this; omega)
  exact CompleteMultipartitePoset.orderIsoFanPoset_mk_one s _

/-- Explicit order embedding of $K_{1, 3}$ (`CompleteMultipartitePoset ![1, 3]`) onto the lower half
of $Q_3$ (`Finset (Fin 3)`), sending layer `0` to `∅` and layer `1` to `{0}, {1}, {2}`. -/
def finsetFinThreeLowerEmb : CompleteMultipartitePoset ![1, 3] ↪o Finset (Fin 3) :=
  (CompleteMultipartitePoset.orderIsoCoFanPoset 3).toOrderEmbedding.trans
    (OrderEmbedding.ofMapLEIff (fun | .bot => ∅ | .leaf i => {i}) fun x y ↦ by
      cases x <;> cases y
      exacts [iff_of_true (Finset.Subset.refl _) le_rfl,
        iff_of_true (Finset.empty_subset _) (CoFanPoset.bot_le_ctor _),
        iff_of_false (by simp) (CoFanPoset.not_leaf_le_bot _), by simp])

theorem finsetFinThreeLowerEmb_def (x : CompleteMultipartitePoset ![1, 3]) :
    finsetFinThreeLowerEmb x =
      match CompleteMultipartitePoset.orderIsoCoFanPoset 3 x with
      | .bot => ∅ | .leaf i => {i} := by rfl

@[simp, grind =] theorem finsetFinThreeLowerEmb_layer_zero (a : Fin (![1, 3] 0)) :
    finsetFinThreeLowerEmb ⟨0, a⟩ = ∅ := by
  rw [finsetFinThreeLowerEmb_def, orderIsoCoFanPoset_mk_zero']

@[simp, grind =] theorem finsetFinThreeLowerEmb_layer_one (i : Fin 3) :
    finsetFinThreeLowerEmb ⟨1, i⟩ = {i} := by simp [finsetFinThreeLowerEmb_def]

/-- Explicit order embedding of $K_{3, 1}$ (`CompleteMultipartitePoset ![3, 1]`) onto the upper half
of $Q_3$ (`Finset (Fin 3)`), sending layer `0` to `{0}ᶜ, {1}ᶜ, {2}ᶜ` and layer `1` to
`Finset.univ`. -/
def finsetFinThreeUpperEmb : CompleteMultipartitePoset ![3, 1] ↪o Finset (Fin 3) :=
  (CompleteMultipartitePoset.orderIsoFanPoset 3).toOrderEmbedding.trans
    (OrderEmbedding.ofMapLEIff (fun | .leaf i => {i}ᶜ | .top => Finset.univ) fun x y ↦ by
      cases x with
      | leaf i =>
        cases y with
        | leaf k =>
          rw [Finset.compl_subset_compl, Finset.singleton_subset_singleton,
            FanPoset.leaf_le_leaf_iff, eq_comm]
        | top => exact iff_of_true (Finset.subset_univ _) (FanPoset.le_top_ctor _)
      | top =>
        cases y with
        | leaf k =>
          refine iff_of_false (fun h ↦ ?_) (FanPoset.not_top_le_leaf k)
          have hk : k ∈ ({k}ᶜ : Finset (Fin 3)) := h (Finset.mem_univ k); simp at hk
        | top => exact iff_of_true (Finset.Subset.refl _) le_rfl)

theorem finsetFinThreeUpperEmb_def (x : CompleteMultipartitePoset ![3, 1]) :
    finsetFinThreeUpperEmb x =
      match CompleteMultipartitePoset.orderIsoFanPoset 3 x with
      | .leaf i => {i}ᶜ | .top => Finset.univ := by rfl

@[simp, grind =] theorem finsetFinThreeUpperEmb_layer_zero (i : Fin 3) :
    finsetFinThreeUpperEmb ⟨0, i⟩ = {i}ᶜ := by simp [finsetFinThreeUpperEmb_def]

@[simp, grind =] theorem finsetFinThreeUpperEmb_layer_one (a : Fin (![3, 1] 1)) :
    finsetFinThreeUpperEmb ⟨1, a⟩ = Finset.univ := by
  rw [finsetFinThreeUpperEmb_def, orderIsoFanPoset_mk_one']

private theorem mem_range_finsetFinThreeLowerEmb_iff (S : Finset (Fin 3)) :
    S ∈ Set.range finsetFinThreeLowerEmb ↔ S.card ≤ 1 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hS ↦ ?_⟩
  · subst hx; rw [finsetFinThreeLowerEmb_def]
    cases CompleteMultipartitePoset.orderIsoCoFanPoset 3 x <;> simp
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
    · obtain rfl := Finset.card_eq_zero.mp h0
      exact ⟨⟨0, ⟨0, Nat.zero_lt_one⟩⟩, finsetFinThreeLowerEmb_layer_zero _⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨⟨1, i⟩, finsetFinThreeLowerEmb_layer_one i⟩

private theorem mem_range_finsetFinThreeUpperEmb_iff (S : Finset (Fin 3)) :
    S ∈ Set.range finsetFinThreeUpperEmb ↔ 2 ≤ S.card := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hS ↦ ?_⟩
  · subst hx; rw [finsetFinThreeUpperEmb_def]
    cases CompleteMultipartitePoset.orderIsoFanPoset 3 x with
    | leaf i => rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    | top => simp
  · have hcompl : Sᶜ.card ≤ 1 := by
      have hsum := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hsum; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcompl with h0 | h1
    · obtain rfl : S = Finset.univ := by
        rw [← compl_compl S, Finset.card_eq_zero.mp h0, Finset.compl_empty]
      exact ⟨⟨1, ⟨0, Nat.zero_lt_one⟩⟩, finsetFinThreeUpperEmb_layer_one _⟩
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      obtain rfl : S = {i}ᶜ := by rw [← compl_compl S, hi]
      exact ⟨⟨0, i⟩, finsetFinThreeUpperEmb_layer_zero i⟩

/-- The induced copies of $K_{1, 3}$ (`finsetFinThreeLowerEmb`) and $K_{3, 1}$
(`finsetFinThreeUpperEmb`) in $Q_3$ are vertex-disjoint. -/
theorem disjoint_range_finsetFinThreeLower_upper :
    Disjoint (Set.range finsetFinThreeLowerEmb) (Set.range finsetFinThreeUpperEmb) := by
  rw [Set.disjoint_left]; intro S hlow hupp
  rw [mem_range_finsetFinThreeLowerEmb_iff] at hlow
  rw [mem_range_finsetFinThreeUpperEmb_iff] at hupp; omega

/-- The induced copies of $K_{1, 3}$ (`finsetFinThreeLowerEmb`) and $K_{3, 1}$
(`finsetFinThreeUpperEmb`) cover all vertices of $Q_3$ (`Finset (Fin 3)`). -/
theorem range_finsetFinThreeLower_union_upper :
    Set.range finsetFinThreeLowerEmb ∪ Set.range finsetFinThreeUpperEmb = Set.univ := by
  ext S
  simp only [Set.mem_union, mem_range_finsetFinThreeLowerEmb_iff,
    mem_range_finsetFinThreeUpperEmb_iff, Set.mem_univ, iff_true]; omega

/-- Section 4 lower-bound chain
$n + \frac{n}{15 \log_2 n} \le R(K_{1, 2}, Q_n) \le R(Q_3, Q_n)$ for all $n \ge 2$, deduced via the
induced embedding $K_{1, 2} \hookrightarrow_o K_{1, 3} \hookrightarrow_o Q_3$. -/
theorem add_div_logb_le_posetRamsey₂_one_two_le_finset_fin_three {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) + (n : ℝ) / (15 * Real.logb 2 (n : ℝ)) ≤
      (posetRamsey₂ (CompleteMultipartitePoset ![1, 2]) (Finset (Fin n)) : ℝ) ∧
    posetRamsey₂ (CompleteMultipartitePoset ![1, 2]) (Finset (Fin n)) ≤
      posetRamsey₂ (Finset (Fin 3)) (Finset (Fin n)) := by
  refine ⟨add_div_logb_le_posetRamsey₂_one_two hn, ?_⟩
  have h12_13 : CompleteMultipartitePoset ![1, 2] ↪o CompleteMultipartitePoset ![1, 3] :=
    CompleteMultipartitePoset.mapLayers (OrderIso.refl (Fin 2)).toOrderEmbedding
      (Fin.cases (by decide) (Fin.cases (by decide) (fun i ↦ i.elim0)))
  exact posetRamsey₂_le_of_orderEmbedding (h12_13.trans finsetFinThreeLowerEmb)
    (OrderIso.refl _).toOrderEmbedding

end CubeThreePartition

end Papers.arxiv_2204_03010
