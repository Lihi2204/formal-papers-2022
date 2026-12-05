module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2206_08837.Inversion

/-!
# Moment Generating Stirling Numbers: Combinatorics, Third-Parameter Sums, and First Kind

Final part of Section 2.1 (lines 76--80 & 308--392) of Ludwig Frank, *Moment Generating Stirling
Numbers and Applications* (`arXiv:2206.08837`): combinatorial occupancy interpretations,
third-parameter summations, moment generating Stirling numbers of the first kind $c_{i, j, k}$,
and orthogonality / inversion with $b_{i, j, k}$.

## Main declarations

- `card_filter_forall_mem_exists_apply_eq`, `card_filter_forall_mem_exists_apply_eq_int`,
  `Fintype.card_forall_exists_inl`, `card_filter_forall_exists_castAdd`,
  `card_filter_forall_exists_castAdd_int`, `card_filter_forall_exists_castAdd_real`.
- `momentStirlingSecond_add_right_eq_sum`,
  `sum_alternating_momentStirlingSecond_natCast_eq_factorial`,
  `sum_alternating_momentStirlingSecond_natCast_eq_zero`,
  `momentStirlingSecond_natCast_add_one_eq_sum_Icc`, `sum_range_momentStirlingSecond_one_right`,
  `sum_range_momentStirlingSecond_one_right_add`.
- `momentStirlingFirst`, `momentStirlingFirst_def`, `RingHom.map_momentStirlingFirst`,
  `momentStirlingFirst_eq_zero_of_lt`, `momentStirlingFirst_zero_param`,
  `momentStirlingFirst_self`, `sum_one_div_factorial_mul_momentStirlingSecond_mul_first`,
  `Real.sum_one_div_factorial_mul_momentStirlingSecond_mul_first`.

## Source correspondence

Source file: `main.tex`, Section 2.1 (lines 76--80 & 308--392):

- Lines 76--80 & 310: `card_filter_forall_mem_exists_apply_eq`,
  `card_filter_forall_mem_exists_apply_eq_int`, `Fintype.card_forall_exists_inl`,
  `card_filter_forall_exists_castAdd`, `card_filter_forall_exists_castAdd_int`,
  `card_filter_forall_exists_castAdd_real`.
- `\label{a31}`--`\label{a34}`,
  `\label{a46}`:
  `momentStirlingSecond_add_right_eq_sum`,
  `sum_alternating_momentStirlingSecond_natCast_eq_factorial`,
  `sum_alternating_momentStirlingSecond_natCast_eq_zero`,
  `momentStirlingSecond_natCast_add_one_eq_sum_Icc`, `sum_range_momentStirlingSecond_one_right`,
  `sum_range_momentStirlingSecond_one_right_add`, `momentStirlingFirst`,
  `momentStirlingFirst_def`, `RingHom.map_momentStirlingFirst`, `momentStirlingFirst_zero_param`,
  `momentStirlingFirst_eq_zero_of_lt`, `momentStirlingFirst_self`,
  `sum_one_div_factorial_mul_momentStirlingSecond_mul_first`,
  `Real.sum_one_div_factorial_mul_momentStirlingSecond_mul_first`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset

private lemma sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) {j l : ℕ}
    (hjl : j ≤ l) :
    ∑ r ∈ Finset.Icc j l, f r = ∑ m ∈ Finset.range (l - j + 1), f (j + m) := by
  refine Finset.sum_nbij' (fun r ↦ r - j) (fun m ↦ j + m) ?_ ?_ ?_ ?_ fun r hr ↦ ?_
  · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
  · intro m hm; have := Finset.mem_range.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r hr; have := (Finset.mem_Icc.mp hr).1; omega
  · intro m _; omega
  · rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1]

/-! ### Combinatorial interpretations -/

section CombinatorialInterpretations

/-- Second combinatorial interpretation (natural-number surjection-extension decomposition): for
finite sets $M_i$ of size $i$ and $M_j \subseteq M_{j + k}$ of sizes $j$ and $j + k$, the number of
maps $f : M_i \to M_{j + k}$ whose image contains $M_j$ equals
$\sum_{r=0}^{k} \binom{k}{r}\, S(i, j + r)\, (j + r)!$. -/
theorem card_filter_forall_mem_exists_apply_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Mi : Finset α) {Mj Mjk : Finset β} (hsub : Mj ⊆ Mjk) {i j k : ℕ}
    (hi : #Mi = i) (hj : #Mj = j) (hjk : #Mjk = j + k) :
    #{f : Mi → Mjk | ∀ y ∈ Mj, ∃ x : Mi, (f x : β) = y} =
      ∑ r ∈ Finset.range (k + 1),
        k.choose r * (Nat.stirlingSecond i (j + r) * (j + r).factorial) := by
  let S₀ : Finset (Mi → Mjk) := {f : Mi → Mjk | ∀ y ∈ Mj, ∃ x : Mi, (f x : β) = y}
  let extra : (Mi → Mjk) → Finset β := fun f ↦ (Finset.univ.image fun x : Mi ↦ (f x : β)) \ Mj
  have hmaps : ∀ f ∈ S₀, extra f ∈ (Mjk \ Mj).powerset := fun f _ ↦
    Finset.mem_powerset.mpr fun y hy ↦ by
      rcases Finset.mem_sdiff.mp hy with ⟨hy_im, hy_not⟩
      rcases Finset.mem_image.mp hy_im with ⟨x, _, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨(f x).2, hy_not⟩
  change #S₀ = _; rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ T ∈ (Mjk \ Mj).powerset,
      #{f ∈ S₀ | extra f = T} = Nat.stirlingSecond i (j + #T) * (j + #T).factorial := by
    intro T hT; rw [Finset.mem_powerset] at hT
    let U : Finset β := Mj ∪ T
    have hdisj : Disjoint Mj T :=
      Finset.disjoint_left.mpr fun y hyMj hyT ↦ (Finset.mem_sdiff.mp (hT hyT)).2 hyMj
    have hUsub : U ⊆ Mjk := Finset.union_subset hsub (hT.trans Finset.sdiff_subset)
    have hUcard : #U = j + #T := by rw [Finset.card_union_of_disjoint hdisj, hj]
    have hbij : #{f ∈ S₀ | extra f = T} = #{g : Mi → U | Function.Surjective g} := by
      symm; refine Finset.card_bij (fun g _ x ↦ ⟨(g x : β), hUsub (g x).2⟩) ?_ ?_ ?_
      · intro g hg
        have hsurj : Function.Surjective g := (Finset.mem_filter.mp hg).2
        have himg : (Finset.univ.image fun x : Mi ↦ (g x : β)) = U := by
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨by rintro ⟨x, rfl⟩; exact (g x).2, fun hyU ↦
            let ⟨x, hx⟩ := hsurj ⟨y, hyU⟩; ⟨x, congrArg Subtype.val hx⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hyMj ↦ ?_⟩,
          by dsimp only [extra]; rw [himg]; exact Finset.union_sdiff_cancel_left hdisj⟩
        obtain ⟨x, hx⟩ := hsurj ⟨y, Finset.mem_union_left T hyMj⟩
        exact ⟨x, congrArg Subtype.val hx⟩
      · intro g₁ _ g₂ _ heq; funext x; exact Subtype.ext (Subtype.mk.inj (congrFun heq x))
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfS, htextra⟩
        have hfMj : ∀ y ∈ Mj, ∃ x : Mi, (f x : β) = y := (Finset.mem_filter.mp hfS).2
        have hmemU (x : Mi) : (f x : β) ∈ U := by
          by_cases hxMj : (f x : β) ∈ Mj
          · exact Finset.mem_union_left T hxMj
          · refine Finset.mem_union_right Mj ?_; rw [← htextra]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hxMj⟩
        refine ⟨fun x ↦ ⟨(f x : β), hmemU x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rintro ⟨y, hyU⟩; rcases Finset.mem_union.mp hyU with hyMj | hyT
        · obtain ⟨x, hx⟩ := hfMj y hyMj; exact ⟨x, Subtype.ext hx⟩
        · rw [← htextra] at hyT
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hyT).1 with ⟨x, _, hx⟩
          exact ⟨x, Subtype.ext hx⟩
    rw [hbij, Finset.card_filter_surjective, Fintype.card_coe, Fintype.card_coe, hUcard, hi,
      mul_comm]
  have hsdiff_card : #(Mjk \ Mj) = k := by
    rw [Finset.card_sdiff_of_subset hsub, hjk, hj, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_powerset_apply_card
    (f := fun r ↦ Nat.stirlingSecond i (j + r) * (j + r).factorial), hsdiff_card]
  simp [smul_eq_mul]

/-- Second combinatorial interpretation over $\mathbb{Z}$: for finite sets $M_i$ of size $i$ and
$M_j \subseteq M_{j + k}$ of sizes $j$ and $j + k$, the number of maps $f : M_i \to M_{j + k}$
whose image contains $M_j$ equals $b_{i, j, k}$. -/
theorem card_filter_forall_mem_exists_apply_eq_int {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Mi : Finset α) {Mj Mjk : Finset β} (hsub : Mj ⊆ Mjk) {i j k : ℕ}
    (hi : #Mi = i) (hj : #Mj = j) (hjk : #Mjk = j + k) :
    ((#{f : Mi → Mjk | ∀ y ∈ Mj, ∃ x : Mi, (f x : β) = y} : ℕ) : ℤ) =
      momentStirlingSecond i j (k : ℤ) := by
  rw [card_filter_forall_mem_exists_apply_eq Mi hsub hi hj hjk]
  have h := momentStirlingSecond_add_natCast i j (0 : ℤ) k
  rw [zero_add] at h; rw [h, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [momentStirlingSecond_zero_param]; push_cast; ring

/-- First combinatorial interpretation on arbitrary finite types $\alpha, \beta, \gamma$: the
cardinality of $\{f : \alpha \to \beta \oplus \gamma \mid \forall b : \beta,\, \exists a : \alpha,\,
f(a) = \mathrm{inl}(b)\}$ cast to any commutative ring $R$ equals
$b_{|\alpha|, |\beta|, |\gamma|}$. -/
theorem Fintype.card_forall_exists_inl {R α β γ : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ]
    [Fintype {f : α → β ⊕ γ // ∀ b : β, ∃ a : α, f a = Sum.inl b}] :
    ((Fintype.card {f : α → β ⊕ γ // ∀ b : β, ∃ a : α, f a = Sum.inl b} : ℕ) : R) =
      momentStirlingSecond (Fintype.card α) (Fintype.card β) (Fintype.card γ : R) := by
  classical
  have hinst : ‹Fintype {f : α → β ⊕ γ // ∀ b : β, ∃ a : α, f a = Sum.inl b}› =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [hinst, Fintype.card_subtype]
  let Mi : Finset α := Finset.univ; let Mjk : Finset (β ⊕ γ) := Finset.univ
  let Mj : Finset (β ⊕ γ) := Finset.univ.image Sum.inl
  have hj : #Mj = Fintype.card β := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
  have hjk : #Mjk = Fintype.card β + Fintype.card γ := by rw [Finset.card_univ, Fintype.card_sum]
  have hbij : #{f : α → β ⊕ γ | ∀ b : β, ∃ a : α, f a = Sum.inl b} =
      #{f : Mi → Mjk | ∀ y ∈ Mj, ∃ x : Mi, (f x : β ⊕ γ) = y} := by
    refine Finset.card_bij (fun f _ x ↦ ⟨f x.1, Finset.mem_univ _⟩) ?_ ?_ ?_
    · intro f hf; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hf).2 b; exact ⟨⟨a, Finset.mem_univ a⟩, ha⟩
    · intro f₁ _ f₂ _ heq; funext a; exact Subtype.mk.inj (congrFun heq ⟨a, Finset.mem_univ a⟩)
    · intro g hg
      refine ⟨fun a ↦ (g ⟨a, Finset.mem_univ a⟩).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩, funext fun ⟨_, _⟩ ↦ rfl⟩
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hg).2 (Sum.inl b)
        (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      exact ⟨x.1, hx⟩
  have hcard : #{f : Mi → Mjk | ∀ y ∈ Mj, ∃ x : Mi, (f x : β ⊕ γ) = y} =
      ∑ r ∈ Finset.range (Fintype.card γ + 1), (Fintype.card γ).choose r *
        (Nat.stirlingSecond (Fintype.card α) (Fintype.card β + r) *
          (Fintype.card β + r).factorial) := by
    convert card_filter_forall_mem_exists_apply_eq Mi (Finset.subset_univ _) Finset.card_univ hj hjk
  rw [hbij, hcard]
  have h := momentStirlingSecond_add_natCast (Fintype.card α) (Fintype.card β) (0 : R)
    (Fintype.card γ)
  rw [zero_add] at h; rw [h, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [momentStirlingSecond_zero_param]; push_cast; ring

/-- First combinatorial interpretation over any commutative ring $R$: for $i, j, k \in \mathbb{N}$,
the number of maps `f : Fin i → Fin (j + k)` placing $i$ distinguishable balls into $j + k$
distinguishable boxes so that none of the first $j$ boxes remain empty equals $b_{i, j, k}$. -/
theorem card_filter_forall_exists_castAdd {R : Type*} [CommRing R] (i j k : ℕ) :
    ((#{f : Fin i → Fin (j + k) | ∀ r : Fin j, ∃ x : Fin i, f x = Fin.castAdd k r} : ℕ) : R) =
      momentStirlingSecond i j (k : R) := by
  classical
  have heq : #{f : Fin i → Fin (j + k) | ∀ r : Fin j, ∃ x : Fin i, f x = Fin.castAdd k r} =
      Fintype.card {g : Fin i → Fin j ⊕ Fin k // ∀ r : Fin j, ∃ x : Fin i, g x = Sum.inl r} := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun f _ x ↦ finSumFinEquiv.symm (f x)) ?_ ?_ ?_
    · intro f hf; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hf).2 r
      exact ⟨x, by dsimp only; rw [hx, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]⟩
    · intro f₁ _ f₂ _ h; funext x; exact finSumFinEquiv.symm.injective (congrFun h x)
    · intro g hg
      refine ⟨fun x ↦ finSumFinEquiv (g x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩,
        funext fun x ↦ finSumFinEquiv.symm_apply_apply (g x)⟩
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hg).2 r
      exact ⟨x, by dsimp only; rw [hx, finSumFinEquiv_apply_left]⟩
  rw [heq, Fintype.card_forall_exists_inl, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- First combinatorial interpretation specialized to $\mathbb{Z}$. -/
theorem card_filter_forall_exists_castAdd_int (i j k : ℕ) :
    ((#{f : Fin i → Fin (j + k) | ∀ r : Fin j, ∃ x : Fin i, f x = Fin.castAdd k r} : ℕ) : ℤ) =
      momentStirlingSecond i j (k : ℤ) := card_filter_forall_exists_castAdd i j k

/-- First combinatorial interpretation specialized to $\mathbb{R}$. -/
theorem card_filter_forall_exists_castAdd_real (i j k : ℕ) :
    ((#{f : Fin i → Fin (j + k) | ∀ r : Fin j, ∃ x : Fin i, f x = Fin.castAdd k r} : ℕ) : ℝ) =
      momentStirlingSecond i j (k : ℝ) := card_filter_forall_exists_castAdd i j k

end CombinatorialInterpretations

/-! ### Summations over the third parameter -/

section ThirdParameterSums

variable {R : Type*} [CommRing R]

private lemma alternating_sum_choose_mul_choose_ring {k s : ℕ} (hsk : s ≤ k) :
    ∑ r ∈ Finset.range (k + 1), (k.choose r : R) * (-1 : R) ^ (k - r) * (r.choose s : R) =
      if s = k then 1 else 0 := by
  rw [(by omega : k + 1 = s + (k - s + 1)), Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range s) fun r hr ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr), Nat.cast_zero, mul_zero], zero_add]
  have hrew : ∑ m ∈ Finset.range (k - s + 1),
      (k.choose (s + m) : R) * (-1 : R) ^ (k - (s + m)) * ((s + m).choose s : R) =
        (k.choose s : R) * ∑ m ∈ Finset.range (k - s + 1),
          (1 : R) ^ m * (-1 : R) ^ (k - s - m) * ((k - s).choose m : R) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcm : k.choose (s + m) * (s + m).choose s = k.choose s * (k - s).choose m := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right s m) (n := k)
    rw [(by omega : k - (s + m) = k - s - m), one_pow, one_mul,
      show (k.choose (s + m) : R) * (-1 : R) ^ (k - s - m) * ((s + m).choose s : R) =
        ((k.choose (s + m) * (s + m).choose s : ℕ) : R) * (-1 : R) ^ (k - s - m) by
        push_cast; ring, hcm]; push_cast; ring
  rw [hrew, ← add_pow (1 : R) (-1 : R) (k - s)]
  rcases eq_or_ne s k with rfl | hne
  · simp
  · simp [hne, zero_pow (by omega : k - s ≠ 0)]

/-- Third-parameter binomial inversion:
$b_{i, j + k_2, k_1} = \sum_{r=0}^{k_2} \binom{k_2}{r} (-1)^{k_2 - r}\, b_{i, j, k_1 + r}$. -/
theorem momentStirlingSecond_add_right_eq_sum (i j k₂ : ℕ) (k₁ : R) :
    momentStirlingSecond i (j + k₂) k₁ = ∑ r ∈ Finset.range (k₂ + 1),
      (k₂.choose r : R) * (-1 : R) ^ (k₂ - r) * momentStirlingSecond i j (k₁ + (r : R)) := by
  symm
  have hexp : ∀ r ∈ Finset.range (k₂ + 1),
      (k₂.choose r : R) * (-1 : R) ^ (k₂ - r) * momentStirlingSecond i j (k₁ + (r : R)) =
        ∑ s ∈ Finset.range (k₂ + 1), momentStirlingSecond i (j + s) k₁ *
          ((k₂.choose r : R) * (-1 : R) ^ (k₂ - r) * (r.choose s : R)) := fun r hr ↦ by
    rw [momentStirlingSecond_add_natCast, Finset.mul_sum]
    have hsub : ∑ s ∈ Finset.range (r + 1), (k₂.choose r : R) * (-1 : R) ^ (k₂ - r) *
        ((r.choose s : R) * momentStirlingSecond i (j + s) k₁) =
          ∑ s ∈ Finset.range (k₂ + 1), (k₂.choose r : R) * (-1 : R) ^ (k₂ - r) *
            ((r.choose s : R) * momentStirlingSecond i (j + s) k₁) := by
      refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hr; omega))
        fun s _ hsr ↦ ?_
      have hlt : r < s := by simp only [Finset.mem_range, not_lt] at hsr; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [hsub]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ s ∈ Finset.range (k₂ + 1), (∑ r ∈ Finset.range (k₂ + 1),
      momentStirlingSecond i (j + s) k₁ *
        ((k₂.choose r : R) * (-1 : R) ^ (k₂ - r) * (r.choose s : R))) =
        momentStirlingSecond i (j + s) k₁ * (if s = k₂ then 1 else 0) := fun s hs ↦ by
    rw [← Finset.mul_sum,
      alternating_sum_choose_mul_choose_ring (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  rw [Finset.sum_congr rfl hinner]; simp [Finset.sum_ite_eq']

/-- For $j \le i$, $\sum_{r=0}^{i - j} \binom{i - j}{r} (-1)^{i - j - r}\, b_{i, j, r} = i!$. -/
theorem sum_alternating_momentStirlingSecond_natCast_eq_factorial {i j : ℕ} (hji : j ≤ i) :
    ∑ r ∈ Finset.range (i - j + 1),
      ((i - j).choose r : R) * (-1 : R) ^ (i - j - r) * momentStirlingSecond i j (r : R) =
        (i.factorial : R) := by
  simpa [Nat.add_sub_of_le hji] using
    (momentStirlingSecond_add_right_eq_sum i j (i - j) (0 : R)).symm

/-- For $j > 0$, $\sum_{r=0}^{i} \binom{i}{r} (-1)^{i - r}\, b_{i, j, r} = 0$. -/
theorem sum_alternating_momentStirlingSecond_natCast_eq_zero (i : ℕ) {j : ℕ} (hj : 0 < j) :
    ∑ r ∈ Finset.range (i + 1),
      (i.choose r : R) * (-1 : R) ^ (i - r) * momentStirlingSecond i j (r : R) = 0 := by
  simpa [momentStirlingSecond_eq_zero_of_lt (by omega : i < j + i)] using
    (momentStirlingSecond_add_right_eq_sum i j i (0 : R)).symm

/-- Telescoping sum $b_{i, j, k + 1} = b_{i, j, 1} + \sum_{r=1}^{k} b_{i, j + 1, r}$. -/
theorem momentStirlingSecond_natCast_add_one_eq_sum_Icc (i j k : ℕ) :
    momentStirlingSecond i j ((k : R) + 1) = momentStirlingSecond i j 1 +
      ∑ r ∈ Finset.Icc 1 k, momentStirlingSecond i (j + 1) (r : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : R) + 1 = ((k : R) + 1) + 1 by push_cast; ring,
      momentStirlingSecond_add_one, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Nat.cast_add, Nat.cast_one, add_assoc]

/-- Power-sum identity $\sum_{r=0}^{k - 1} b_{i, 1, r} = k^i$ for $i \ge 1$ and $k \ge 1$. -/
theorem sum_range_momentStirlingSecond_one_right {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range k, momentStirlingSecond i 1 (r : R) = (k : R) ^ i := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := momentStirlingSecond_natCast_add_one_eq_sum_Icc (R := R) i 0 k'
  rw [momentStirlingSecond_zero_right, momentStirlingSecond_zero_right, one_pow, zero_add] at h
  rw [Finset.sum_range_succ' _ k', Nat.cast_zero, momentStirlingSecond_one_right, zero_add,
    one_pow, zero_pow (by omega : i ≠ 0), sub_zero]
  rcases eq_or_ne k' 0 with rfl | hk'
  · simp
  · rw [sum_Icc_eq_sum_range (fun r ↦ momentStirlingSecond i 1 (r : R)) (by omega : 1 ≤ k')] at h
    have hshift : ∑ x ∈ Finset.range k', momentStirlingSecond i 1 (((x + 1 : ℕ) : R)) =
        ∑ m ∈ Finset.range (k' - 1 + 1), momentStirlingSecond i 1 (((1 + m : ℕ) : R)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k')]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
    rw [hshift, add_comm, ← h, Nat.cast_add, Nat.cast_one]

/-- Shifted power-sum $\sum_{r=0}^{k - 1} b_{i, 1, l + r} = (k + l)^i - l^i$ for $i, l, k \ge 1$. -/
theorem sum_range_momentStirlingSecond_one_right_add {i l k : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l)
    (hk : 1 ≤ k) : ∑ r ∈ Finset.range k, momentStirlingSecond i 1 ((l : R) + (r : R)) =
      ((k : R) + (l : R)) ^ i - (l : R) ^ i := by
  have htot := sum_range_momentStirlingSecond_one_right (R := R) hi (by omega : 1 ≤ l + k)
  have hlow := sum_range_momentStirlingSecond_one_right (R := R) hi hl
  rw [Finset.sum_range_add, hlow, Nat.cast_add] at htot
  have hcast : ∑ r ∈ Finset.range k, momentStirlingSecond i 1 ((l : R) + (r : R)) =
      ∑ x ∈ Finset.range k, momentStirlingSecond i 1 (((l + x : ℕ) : R)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_add]
  rw [hcast, add_comm (k : R) (l : R)]; linear_combination htot

end ThirdParameterSums

/-! ### Moment generating Stirling numbers of the first kind and orthogonality / inversion -/

/-- For integers $i, j \ge 0$ and parameter $k$ in a commutative ring $R$, the moment generating
Stirling number of the first kind is
$c_{i, j, k} = \sum_{r=j}^{i} \binom{r}{j} (-k)^{r - j} s(i, r)$, where $s(i, r)$ is the signed
Stirling number of the first kind. -/
def momentStirlingFirst {R : Type*} [CommRing R] (i j : ℕ) (k : R) : R :=
  ∑ r ∈ Finset.Icc j i, (r.choose j : R) * (-k) ^ (r - j) * (Nat.signedStirlingFirst i r : R)

/-- Explicit sum unfolding of `momentStirlingFirst`. -/
theorem momentStirlingFirst_def {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    momentStirlingFirst i j k = ∑ r ∈ Finset.Icc j i,
      (r.choose j : R) * (-k) ^ (r - j) * (Nat.signedStirlingFirst i r : R) := rfl

/-- Ring homomorphisms preserve moment generating Stirling numbers of the first kind. -/
theorem RingHom.map_momentStirlingFirst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i j : ℕ) (k : R) : f (momentStirlingFirst i j k) = momentStirlingFirst i j (f k) := by
  simp [momentStirlingFirst_def]

section FirstKindBasic

variable {R : Type*} [CommRing R]

/-- Moment generating Stirling numbers of the first kind vanish above the diagonal ($i < j$). -/
theorem momentStirlingFirst_eq_zero_of_lt {i j : ℕ} (h : i < j) (k : R) :
    momentStirlingFirst i j k = 0 := by
  rw [momentStirlingFirst_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- At parameter $k = 0$, $c_{i, j, 0} = s(i, j)$ in any commutative ring $R$. -/
@[simp, grind =] theorem momentStirlingFirst_zero_param (i j : ℕ) :
    momentStirlingFirst i j (0 : R) = (Nat.signedStirlingFirst i j : R) := by
  rcases lt_or_ge i j with hlt | hji
  · rw [momentStirlingFirst_eq_zero_of_lt hlt, Nat.signedStirlingFirst_eq_zero_of_lt hlt,
      Int.cast_zero]
  · rw [momentStirlingFirst_def]
    have hterm : ∀ r ∈ Finset.Icc j i, (r.choose j : R) * (-(0 : R)) ^ (r - j) *
        (Nat.signedStirlingFirst i r : R) =
          if r = j then (Nat.signedStirlingFirst i j : R) else 0 := fun r hr ↦ by
      have hjr : j ≤ r := (Finset.mem_Icc.mp hr).1
      rcases eq_or_ne r j with rfl | hne
      · simp
      · simp [hne, zero_pow (by omega : r - j ≠ 0)]
    rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_ite_eq', Finset.mem_Icc, hji]

/-- Main-diagonal evaluation $c_{i, i, k} = 1$. -/
@[simp, grind =] theorem momentStirlingFirst_self (i : ℕ) (k : R) : momentStirlingFirst i i k = 1 :=
  by rw [momentStirlingFirst_def, Finset.Icc_self, Finset.sum_singleton]; simp

end FirstKindBasic

/-- Orthogonality and inversion identity between moment generating Stirling numbers of the second
and first kinds over any field $R$ of characteristic zero:
$\sum_{r=j}^{i} \frac{1}{r!}\, b_{i, r, k_1}\, c_{r, j, k_2} = \binom{i}{j} (k_1 - k_2)^{i - j}$. -/
theorem sum_one_div_factorial_mul_momentStirlingSecond_mul_first {R : Type*} [Field R]
    [CharZero R] (i j : ℕ) (k₁ k₂ : R) : ∑ r ∈ Finset.Icc j i,
      (1 / (r.factorial : R)) * momentStirlingSecond i r k₁ * momentStirlingFirst r j k₂ =
        (i.choose j : R) * (k₁ - k₂) ^ (i - j) := by
  rcases lt_or_ge i j with hlt | hji
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_mul]
  · have hdiv (r : ℕ) : (1 / (r.factorial : R)) * momentStirlingSecond i r k₁ =
        ∑ s ∈ Finset.range (i + 1),
          (i.choose s : R) * k₁ ^ (i - s) * (Nat.stirlingSecond s r : R) := by
      have hfac : (r.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      rw [momentStirlingSecond_eq_sum_pow_mul_zero_param, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [momentStirlingSecond_zero_param]; field_simp [hfac]
    have hc : ∀ r ∈ Finset.Icc j i, momentStirlingFirst r j k₂ = ∑ l ∈ Finset.Icc j i,
        (l.choose j : R) * (-k₂) ^ (l - j) * (Nat.signedStirlingFirst r l : R) := fun r hr ↦ by
      rw [momentStirlingFirst_def]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hr).2)
        fun l hl1 hl2 ↦ ?_
      rcases Finset.mem_Icc.mp hl1 with ⟨hjl, _⟩
      simp only [Finset.mem_Icc, hjl, true_and, not_le] at hl2
      simp [Nat.signedStirlingFirst_eq_zero_of_lt hl2]
    have hterm : ∀ r ∈ Finset.Icc j i,
        (1 / (r.factorial : R)) * momentStirlingSecond i r k₁ * momentStirlingFirst r j k₂ =
          ∑ l ∈ Finset.Icc j i, ∑ s ∈ Finset.range (i + 1),
            (i.choose s : R) * k₁ ^ (i - s) * ((l.choose j : R) * (-k₂) ^ (l - j)) *
              ((Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R)) := fun r hr ↦ by
      rw [hdiv r, hc r hr, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have horth : ∀ s ∈ Finset.range (i + 1), ∀ l ∈ Finset.Icc j i,
        ∑ r ∈ Finset.Icc j i, (Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R) =
          if s = l then 1 else 0 := fun s hs l hl ↦ by
      have hsi : s ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hjl : j ≤ l := (Finset.mem_Icc.mp hl).1
      have hfull : ∑ r ∈ Finset.range (i + 1),
          (Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R) =
            if s = l then 1 else 0 := by
        have hsub : ∑ r ∈ Finset.range (s + 1),
            (Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R) =
              ∑ r ∈ Finset.range (i + 1),
                (Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hrs ↦ ?_
          have hlt : s < r := by simp only [Finset.mem_range, not_lt] at hrs; omega
          simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
        rw [← hsub]; simpa using congrArg (Int.castRingHom R)
          (Nat.sum_stirlingSecond_mul_signedStirlingFirst s l)
      rw [← hfull]; refine Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)) fun r hr1 hr2 ↦ ?_
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
      simp only [Finset.mem_Icc, hri, and_true, not_le] at hr2
      simp [Nat.signedStirlingFirst_eq_zero_of_lt (lt_of_lt_of_le hr2 hjl)]
    have hl_eval : ∀ l ∈ Finset.Icc j i, (∑ r ∈ Finset.Icc j i, ∑ s ∈ Finset.range (i + 1),
        (i.choose s : R) * k₁ ^ (i - s) * ((l.choose j : R) * (-k₂) ^ (l - j)) *
          ((Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R))) =
        (i.choose l : R) * k₁ ^ (i - l) * ((l.choose j : R) * (-k₂) ^ (l - j)) := fun l hl ↦ by
      rw [Finset.sum_comm]
      have hs_eval : ∀ s ∈ Finset.range (i + 1), (∑ r ∈ Finset.Icc j i, (i.choose s : R) *
          k₁ ^ (i - s) * ((l.choose j : R) * (-k₂) ^ (l - j)) *
            ((Nat.stirlingSecond s r : R) * (Nat.signedStirlingFirst r l : R))) =
          (i.choose s : R) * k₁ ^ (i - s) * ((l.choose j : R) * (-k₂) ^ (l - j)) *
            (if s = l then 1 else 0) := fun s hs ↦ by rw [← Finset.mul_sum, horth s hs l hl]
      rw [Finset.sum_congr rfl hs_eval]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)]
    rw [Finset.sum_congr rfl hl_eval, sum_Icc_eq_sum_range _ hji]
    have hreindex : ∑ m ∈ Finset.range (i - j + 1), (i.choose (j + m) : R) * k₁ ^ (i - (j + m)) *
        (((j + m).choose j : R) * (-k₂) ^ (j + m - j)) = (i.choose j : R) *
          ∑ m ∈ Finset.range (i - j + 1),
            (-k₂) ^ m * k₁ ^ (i - j - m) * ((i - j).choose m : R) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcm : i.choose (j + m) * (j + m).choose j = i.choose j * (i - j).choose m := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right j m) (n := i)
      rw [Nat.add_sub_cancel_left, (by omega : i - (j + m) = i - j - m),
        show (i.choose (j + m) : R) * k₁ ^ (i - j - m) * (((j + m).choose j : R) * (-k₂) ^ m) =
          ((i.choose (j + m) * (j + m).choose j : ℕ) : R) * (-k₂) ^ m * k₁ ^ (i - j - m) by
          push_cast; ring, hcm]; push_cast; ring
    rw [hreindex, ← add_pow (-k₂) k₁ (i - j)]; ring

/-- Real specialization of the orthogonality and inversion identity:
$\sum_{r=j}^{i} \frac{1}{r!}\, b_{i, r, k_1}\, c_{r, j, k_2} = \binom{i}{j} (k_1 - k_2)^{i - j}$. -/
theorem Real.sum_one_div_factorial_mul_momentStirlingSecond_mul_first (i j : ℕ) (k₁ k₂ : ℝ) :
    ∑ r ∈ Finset.Icc j i,
        (1 / (r.factorial : ℝ)) * momentStirlingSecond i r k₁ * momentStirlingFirst r j k₂ =
      (i.choose j : ℝ) * (k₁ - k₂) ^ (i - j) :=
  Papers.arxiv_2206_08837.sum_one_div_factorial_mul_momentStirlingSecond_mul_first i j k₁ k₂

end Papers.arxiv_2206_08837
