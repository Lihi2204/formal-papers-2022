module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Pittet, Bogdan Stankov, "Coulhon
   Saloff-Coste isoperimetric inequalities for finitely generated groups", arXiv:2211.03227,
   https://arxiv.org/abs/2211.03227. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03227.Defs

/-!
# Growth of Balls and Mass Transportation

This module formalizes Section 4.1 of *Coulhon Saloff-Coste isoperimetric inequalities for
finitely generated groups* (`arXiv:2211.03227`): successive sphere and ball growth bounds, the
mass-transport set $\Omega_g = \{x \in \Omega : x g \notin \Omega\}$ with Gromov's first-exit
bound $|\Omega_g| \le |g|_S |\partial_S \Omega|$, the ray sets
$R_x^r(\Omega) = \{(x, g) : |g|_S \le r,\, x g \notin \Omega\}$, the double-counting identity, and
lower bounds on $|R_x^r(\Omega)|$ via the generalized growth inverse $\Phi_S$.

## Main declarations

- `Papers.«arxiv-2211.03227».lemmaspheres`
- `Papers.«arxiv-2211.03227».lemmaballs`
- `Papers.«arxiv-2211.03227».card_wordBallReal_add_le_pow`
- `Papers.«arxiv-2211.03227».card_wordBallReal_le_pow_mul`
- `Papers.«arxiv-2211.03227».massTransportSet`
- `Papers.«arxiv-2211.03227».firstExitOfWord`
- `Papers.«arxiv-2211.03227».firstExit`
- `Papers.«arxiv-2211.03227».lemmatransport`
- `Papers.«arxiv-2211.03227».rays`
- `Papers.«arxiv-2211.03227».lemmatwocount`
- `Papers.«arxiv-2211.03227».lemma35`
- `Papers.«arxiv-2211.03227».lemmaconclude`

## Source correspondence

- `main.tex` §4.1 (lines 320–460):
  - `\label{lemmaspheres}` (line 327): `lemmaspheres`.
  - `\label{lemmaballs}` (line 337): `lemmaballs`, `card_wordBallReal_add_le_pow`.
  - Mass transportation and first exit (lines 353–370): `massTransportSet`, `firstExitOfWord`,
    `firstExit` (formalizing $x g_k$ as used in line 385 rather than the typographical omission of
    $x$ in line 366).
  - `\label{lemmatransport}` (line 372): `lemmatransport`.
  - Rays and `\label{lemmatwocount}` (lines 391–411): `rays`, `lemmatwocount`.
  - `\label{lemma35}` (line 415): `lemma35`.
  - `\label{lemmaconclude}` (line 444): `lemmaconclude`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2211_03227

section GrowthOfBalls

variable {G : Type*} [Group G]

private lemma exists_mem_wordSphereFinset_mul_mem_of_one_le [DecidableEq G] {S : Finset G}
    (hSymm : (S : Set G)⁻¹ = (S : Set G)) {m : ℕ} (hm : 1 ≤ m) {x : G}
    (hx : x ∈ Group.wordSphereFinset S m) :
    ∃ y ∈ Group.wordSphereFinset S (m - 1), ∃ s ∈ S, x = y * s := by
  obtain ⟨hx_cl, hx_len⟩ := Group.mem_wordSphereFinset_iff.mp hx
  have hsub_cl : (Submonoid.closure (S : Set G) : Set G) =
      (Subgroup.closure (S : Set G) : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hSymm, Set.union_self]
  have hx_mon : x ∈ Submonoid.closure (S : Set G) := by
    rwa [← SetLike.mem_coe, hsub_cl]
  obtain ⟨w, hw, hw_len⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hx_mon
  rw [← Group.wordLength_eq_setWordLength_of_symm hSymm, hx_len] at hw_len
  have hw_ne : w ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hw_len
    omega
  let y : G := w.dropLast.prod
  let s : G := w.getLast hw_ne
  have hw_eq : w.dropLast ++ [s] = w := List.dropLast_append_getLast hw_ne
  have hs : s ∈ S := hw.1 s (List.getLast_mem hw_ne)
  have hy_word : Monoid.IsWordOver (S : Set G) w.dropLast y :=
    ⟨fun a ha ↦ hw.1 a (List.mem_of_mem_dropLast ha), rfl⟩
  have hy_cl : y ∈ Subgroup.closure (S : Set G) := by
    rw [← SetLike.mem_coe, ← hsub_cl]
    exact hy_word.mem_closure
  have hy_len_le : Group.wordLength (S : Set G) y ≤ m - 1 := by
    rw [Group.wordLength_eq_setWordLength_of_symm hSymm]
    exact (Monoid.setWordLength_le_length hy_word).trans (by simp [List.length_dropLast, hw_len])
  have hxy_eq : x = y * s := by
    rw [← hw.2, ← hw_eq, List.prod_append, List.prod_singleton]
  have hs_cl : s ∈ Subgroup.closure (S : Set G) := Subgroup.subset_closure (Finset.mem_coe.mpr hs)
  have hs_len : Group.wordLength (S : Set G) s ≤ 1 :=
    Group.wordLength_le_one_of_mem (Finset.mem_coe.mpr hs)
  have htri : Group.wordLength (S : Set G) x ≤
      Group.wordLength (S : Set G) y + Group.wordLength (S : Set G) s :=
    hxy_eq ▸ Group.wordLength_mul_le_of_mem_closure hy_cl hs_cl
  have hy_len : Group.wordLength (S : Set G) y = m - 1 := by omega
  exact ⟨y, Group.mem_wordSphereFinset_iff.mpr ⟨hy_cl, hy_len⟩, s, hs, hxy_eq⟩

/-- Successive sphere bound: for `2 ≤ r`,
`|S(r)| ≤ (|S| - 1) * |S(r - 1)|`. -/
lemma lemmaspheres {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {r : ℕ}
    (hr : 2 ≤ r) :
    (wordSphereReal S (r : ℝ)).card ≤
      (S.card - 1) * (wordSphereReal S ((r - 1 : ℕ) : ℝ)).card := by
  classical
  rw [wordSphereReal_natCast, wordSphereReal_natCast]
  let f : {y : G // y ∈ Group.wordSphereFinset S (r - 1)} → Finset G := fun y ↦
    let t :=
      (exists_mem_wordSphereFinset_mul_mem_of_one_le hS.inv_eq (by omega) y.2).choose_spec.2.choose
    (S.erase t⁻¹).image fun s ↦ y.1 * s
  have hsub : Group.wordSphereFinset S r ⊆
      (Group.wordSphereFinset S (r - 1)).attach.biUnion f := by
    intro x hx
    obtain ⟨y, hy, s, hs, rfl⟩ :=
      exists_mem_wordSphereFinset_mul_mem_of_one_le hS.inv_eq (by omega) hx
    refine Finset.mem_biUnion.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, ?_⟩
    dsimp only [f]
    refine Finset.mem_image.mpr ⟨s, ?_, rfl⟩
    have hspec :=
      (exists_mem_wordSphereFinset_mul_mem_of_one_le hS.inv_eq (by omega) hy).choose_spec
    let z := (exists_mem_wordSphereFinset_mul_mem_of_one_le hS.inv_eq (by omega) hy).choose
    let t := hspec.2.choose
    have hz : z ∈ Group.wordSphereFinset S (r - 1 - 1) := hspec.1
    have hy_eq : y = z * t := hspec.2.choose_spec.2
    refine Finset.mem_erase.mpr ⟨fun hst ↦ ?_, hs⟩
    have hx_eq : y * s = z := by
      have hst' : s = t⁻¹ := hst
      rw [hst']
      exact (congrArg (· * t⁻¹) hy_eq).trans (mul_inv_cancel_right z t)
    have hxr := (Group.mem_wordSphereFinset_iff.mp hx).2
    have hzr := (Group.mem_wordSphereFinset_iff.mp hz).2
    rw [hx_eq] at hxr
    omega
  have hcard_f : ∀ y ∈ (Group.wordSphereFinset S (r - 1)).attach, (f y).card ≤ S.card - 1 := by
    rintro ⟨y, hy⟩ _
    dsimp only [f]
    have hspec :=
      (exists_mem_wordSphereFinset_mul_mem_of_one_le hS.inv_eq (by omega) hy).choose_spec
    let t := hspec.2.choose
    have ht : t ∈ S := hspec.2.choose_spec.1
    have htinv : t⁻¹ ∈ S := Finset.mem_coe.mp (hS.inv_mem (Finset.mem_coe.mpr ht))
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem htinv]
  calc
    (Group.wordSphereFinset S r).card
        ≤ ((Group.wordSphereFinset S (r - 1)).attach.biUnion f).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ (Group.wordSphereFinset S (r - 1)).attach, (f y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ (Group.wordSphereFinset S (r - 1)).attach, (S.card - 1) :=
        Finset.sum_le_sum hcard_f
    _ = (S.card - 1) * (Group.wordSphereFinset S (r - 1)).card := by
        rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]

/-- Successive ball growth bound: for nonempty `S` and `2 ≤ r`,
`|B_S(r)| ≤ |S| * |B_S(r - 1)|`. -/
lemma lemmaballs {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hSne : S.Nonempty) {r : ℕ} (hr : 2 ≤ r) :
    (wordBallReal S (r : ℝ)).card ≤ S.card * (wordBallReal S ((r - 1 : ℕ) : ℝ)).card := by
  classical
  have hsphere : Group.sphericalGrowth S r ≤ (S.card - 1) * Group.sphericalGrowth S (r - 1) := by
    simpa only [wordSphereReal_natCast, Group.card_wordSphereFinset] using lemmaspheres hS hr
  rw [card_wordBallReal_natCast, card_wordBallReal_natCast]
  have hr_eq : r = (r - 1) + 1 := by omega
  calc
    Group.wordGrowth S r
        = Group.wordGrowth S (r - 1) + Group.sphericalGrowth S (r - 1 + 1) := by
          conv_lhs => rw [hr_eq]
          exact Group.wordGrowth_succ S (r - 1)
    _ = Group.wordGrowth S (r - 1) + Group.sphericalGrowth S r := by
          rw [← hr_eq]
    _ ≤ Group.wordGrowth S (r - 1) + (S.card - 1) * Group.sphericalGrowth S (r - 1) :=
          Nat.add_le_add_left hsphere _
    _ ≤ Group.wordGrowth S (r - 1) + (S.card - 1) * Group.wordGrowth S (r - 1) :=
          Nat.add_le_add_left
            (Nat.mul_le_mul_left _ (Group.sphericalGrowth_le_wordGrowth S (r - 1))) _
    _ = (1 + (S.card - 1)) * Group.wordGrowth S (r - 1) := by
          rw [add_mul, one_mul]
    _ = S.card * Group.wordGrowth S (r - 1) := by
          rw [Nat.add_sub_cancel' hSne.card_pos]

/-- Iterated ball growth bound: for nonempty `S`, `1 ≤ m`, and `k : ℕ`,
`|B_S(m + k)| ≤ |S|^k * |B_S(m)|`. -/
lemma card_wordBallReal_add_le_pow {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (hSne : S.Nonempty) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    (wordBallReal S ((m + k : ℕ) : ℝ)).card ≤ S.card ^ k * (wordBallReal S (m : ℝ)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := lemmaballs hS hSne (r := m + k + 1) (by omega)
    rw [show m + k + 1 - 1 = m + k by omega] at hstep
    calc
      (wordBallReal S ((m + (k + 1) : ℕ) : ℝ)).card
          ≤ S.card * (wordBallReal S ((m + k : ℕ) : ℝ)).card := by
            simpa only [Nat.add_assoc] using hstep
      _ ≤ S.card * (S.card ^ k * (wordBallReal S (m : ℝ)).card) := Nat.mul_le_mul_left _ ih
      _ = S.card ^ (k + 1) * (wordBallReal S (m : ℝ)).card := by
            rw [← mul_assoc, ← pow_succ']

/-- Real-radius iterated ball growth bound: for nonempty `S`, `1 ≤ r₁`, and `r₂ ≤ r₁ + k`,
`|B_S(r₂)| ≤ |S|^k * |B_S(r₁)|`. -/
lemma card_wordBallReal_le_pow_mul {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (hSne : S.Nonempty) {r₁ r₂ : ℝ}
    (hr₁ : 1 ≤ r₁) {k : ℕ} (hk : r₂ ≤ r₁ + (k : ℝ)) :
    (wordBallReal S r₂).card ≤ S.card ^ k * (wordBallReal S r₁).card := by
  have hm : 1 ≤ ⌊r₁⌋₊ := Nat.le_floor (by exact_mod_cast hr₁)
  have hfloor : ⌊r₂⌋₊ ≤ ⌊r₁⌋₊ + k := by
    by_cases hr₂ : 0 ≤ r₂
    · have h1 : (⌊r₂⌋₊ : ℝ) ≤ r₂ := Nat.floor_le hr₂
      have h2 : r₁ < (⌊r₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r₁
      have hlt : (⌊r₂⌋₊ : ℝ) < ((⌊r₁⌋₊ + k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
    · rw [Nat.floor_of_nonpos (not_le.mp hr₂).le]
      exact Nat.zero_le _
  calc
    (wordBallReal S r₂).card
        ≤ (wordBallReal S ((⌊r₁⌋₊ + k : ℕ) : ℝ)).card := by
          by_cases hr₂ : 0 ≤ r₂
          · classical
            rw [wordBallReal_of_nonneg hr₂, wordBallReal_natCast, Group.card_wordBall,
              Group.card_wordBall]
            exact Group.wordGrowth_mono hfloor
          · rw [wordBallReal_of_neg (not_le.mp hr₂), Finset.card_empty]
            exact Nat.zero_le _
    _ ≤ S.card ^ k * (wordBallReal S (⌊r₁⌋₊ : ℝ)).card :=
          card_wordBallReal_add_le_pow hS hSne hm k
    _ = S.card ^ k * (wordBallReal S r₁).card := by
          rw [card_wordBallReal_natCast, card_wordBallReal_of_nonneg (zero_le_one.trans hr₁)]

end GrowthOfBalls

section MassTransport

variable {G : Type*} [Group G]

/-- Mass-transport subset $\Omega_g = \{x \in \Omega : x g \notin \Omega\}$. -/
noncomputable def massTransportSet (Ω : Finset G) (g : G) : Finset G :=
  by classical exact Ω.filter fun x ↦ x * g ∉ Ω

/-- Definitional unfolding of `massTransportSet`. -/
lemma massTransportSet_def (Ω : Finset G) (g : G) :
    massTransportSet Ω g = by classical exact Ω.filter fun x ↦ x * g ∉ Ω := rfl

/-- Membership characterization for `massTransportSet Ω g`. -/
@[simp, grind =] lemma mem_massTransportSet_iff {Ω : Finset G} {g x : G} :
    x ∈ massTransportSet Ω g ↔ x ∈ Ω ∧ x * g ∉ Ω := by
  classical
  rw [massTransportSet_def]
  exact Finset.mem_filter

/-- `massTransportSet Ω g` is a subset of `Ω`. -/
lemma massTransportSet_subset (Ω : Finset G) (g : G) :
    massTransportSet Ω g ⊆ Ω := by
  classical
  rw [massTransportSet_def]
  exact Finset.filter_subset _ _

/-- For the identity element `1`, `massTransportSet Ω 1` is empty. -/
@[simp] lemma massTransportSet_one (Ω : Finset G) :
    massTransportSet Ω 1 = ∅ := by
  ext x
  simp

/-- First-exit point $x g_k$ along the path determined by a word `w : List G` starting at `x`. -/
noncomputable def firstExitOfWord (Ω : Finset G) (w : List G) (x : G) : G :=
  match w with
  | [] => x
  | s :: w' => by classical exact if x * s ∈ Ω then firstExitOfWord Ω w' (x * s) else x

/-- Definitional unfolding of `firstExitOfWord` on `[]`. -/
@[simp] lemma firstExitOfWord_nil (Ω : Finset G) (x : G) :
    firstExitOfWord Ω [] x = x := rfl

/-- Definitional unfolding of `firstExitOfWord` on `s :: w'`. -/
lemma firstExitOfWord_cons (Ω : Finset G) (s : G) (w' : List G) (x : G) :
    firstExitOfWord Ω (s :: w') x =
      by classical exact if x * s ∈ Ω then firstExitOfWord Ω w' (x * s) else x := rfl

private noncomputable def firstExitIdxOfWord (Ω : Finset G) (w : List G) (x : G) : ℕ :=
  match w with
  | [] => 0
  | s :: w' => by classical exact if x * s ∈ Ω then firstExitIdxOfWord Ω w' (x * s) + 1 else 0

private lemma firstExitOfWord_mem_innerBoundary_of_word {S Ω : Finset G} :
    ∀ {w : List G} {x : G}, (∀ s ∈ w, s ∈ S) → x ∈ Ω → x * w.prod ∉ Ω →
      firstExitOfWord Ω w x ∈ innerBoundary S Ω
  | [], x, _, hx, hxw => by
    rw [List.prod_nil, mul_one] at hxw
    exact absurd hx hxw
  | s :: w', x, hw, hx, hxw => by
    classical
    rw [firstExitOfWord_cons]
    split_ifs with hxs
    · rw [List.prod_cons, ← mul_assoc] at hxw
      exact firstExitOfWord_mem_innerBoundary_of_word
        (fun a ha ↦ hw a (List.mem_cons_of_mem s ha)) hxs hxw
    · exact mem_innerBoundary_iff.mpr ⟨hx, s, hw s List.mem_cons_self, hxs⟩

private lemma firstExitIdxOfWord_lt_length {Ω : Finset G} :
    ∀ {w : List G} {x : G}, x ∈ Ω → x * w.prod ∉ Ω →
      firstExitIdxOfWord Ω w x < w.length
  | [], x, hx, hxw => by
    rw [List.prod_nil, mul_one] at hxw
    exact absurd hx hxw
  | s :: w', x, hx, hxw => by
    classical
    rw [firstExitIdxOfWord]
    split_ifs with hxs
    · rw [List.prod_cons, ← mul_assoc] at hxw
      exact Nat.succ_lt_succ (firstExitIdxOfWord_lt_length hxs hxw)
    · exact Nat.zero_lt_succ _

private lemma mul_take_firstExitIdxOfWord {Ω : Finset G} :
    ∀ (w : List G) (x : G),
      x * (w.take (firstExitIdxOfWord Ω w x)).prod = firstExitOfWord Ω w x
  | [], x => by simp [firstExitIdxOfWord]
  | s :: w', x => by
    classical
    rw [firstExitIdxOfWord, firstExitOfWord_cons]
    split_ifs with hxs
    · rw [List.take_succ_cons, List.prod_cons, ← mul_assoc]
      exact mul_take_firstExitIdxOfWord w' (x * s)
    · simp

/-- Existence of a minimal-length word over a symmetric generating set `S` representing `g`. -/
lemma exists_minimalWord (S : Finset G)
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (g : G) :
    ∃ w : List G, Monoid.IsWordOver (S : Set G) w g ∧
      w.length = Group.wordLength (S : Set G) g := by
  have hsub : (Submonoid.closure (S : Set G) : Set G) =
      (Subgroup.closure (S : Set G) : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self]
  have hcl : g ∈ Submonoid.closure (S : Set G) := by
    rw [← SetLike.mem_coe, hsub, hS.closure_eq_top]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  exact ⟨w, hw, hlen.trans (Group.wordLength_eq_setWordLength_of_symm hS.inv_eq g).symm⟩

/-- Chosen first-exit point $E_g(x) \in \partial_S \Omega$ along a fixed minimal-length word
over `S` representing `g`. -/
noncomputable def firstExit (S Ω : Finset G)
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (g x : G) : G :=
  firstExitOfWord Ω (exists_minimalWord S hS g).choose x

/-- Definitional unfolding of `firstExit`. -/
lemma firstExit_def (S Ω : Finset G)
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (g x : G) :
    firstExit S Ω hS g x = firstExitOfWord Ω (exists_minimalWord S hS g).choose x := rfl

/-- For `x ∈ massTransportSet Ω g`, `firstExit S Ω hS g x` lies in `innerBoundary S Ω`. -/
lemma firstExit_mem_innerBoundary {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {g x : G}
    (hx : x ∈ massTransportSet Ω g) :
    firstExit S Ω hS g x ∈ innerBoundary S Ω := by
  obtain ⟨hxΩ, hxg⟩ := mem_massTransportSet_iff.mp hx
  have hw := (exists_minimalWord S hS g).choose_spec.1
  rw [firstExit_def]
  exact firstExitOfWord_mem_innerBoundary_of_word
    (fun s hs ↦ Finset.mem_coe.mp (hw.1 s hs)) hxΩ (hw.2.symm ▸ hxg)

/-- Fiber cardinality bound: for each `b : G`, at most `|g|_S` points of `massTransportSet Ω g`
exit at `b`. -/
lemma card_filter_firstExit_eq_le [DecidableEq G] {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (g b : G) :
    ((massTransportSet Ω g).filter fun x ↦ firstExit S Ω hS g x = b).card ≤
      Group.wordLength (S : Set G) g := by
  let w := (exists_minimalWord S hS g).choose
  have hspec := (exists_minimalWord S hS g).choose_spec
  have hlen : w.length = Group.wordLength (S : Set G) g := hspec.2
  have hprod : w.prod = g := hspec.1.2
  rw [← hlen, ← Finset.card_range w.length]
  refine Finset.card_le_card_of_injOn (firstExitIdxOfWord Ω w) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, mem_massTransportSet_iff] at hx
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (firstExitIdxOfWord_lt_length hx.1.1 (hprod.symm ▸ hx.1.2)))
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    simp only [firstExit_def] at hx₁ hx₂
    have h1 : x₁ * (w.take (firstExitIdxOfWord Ω w x₁)).prod = b := by
      rw [mul_take_firstExitIdxOfWord]
      exact hx₁.2
    have h2 : x₂ * (w.take (firstExitIdxOfWord Ω w x₂)).prod = b := by
      rw [mul_take_firstExitIdxOfWord]
      exact hx₂.2
    rw [← heq] at h2
    exact mul_right_cancel (h1.trans h2.symm)

/-- Gromov mass-transport inequality: `|Ω_g| ≤ |g|_S * |∂_S Ω|`. -/
lemma lemmatransport {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (Ω : Finset G) (g : G) :
    (massTransportSet Ω g).card ≤ Group.wordLength (S : Set G) g * (innerBoundary S Ω).card := by
  classical
  have hfib : (massTransportSet Ω g).card =
      ∑ b ∈ innerBoundary S Ω,
        ((massTransportSet Ω g).filter fun x ↦ firstExit S Ω hS g x = b).card :=
    Finset.card_eq_sum_card_fiberwise (f := firstExit S Ω hS g)
      (s := massTransportSet Ω g) (t := innerBoundary S Ω) fun x hx ↦
      firstExit_mem_innerBoundary hS hx
  calc
    (massTransportSet Ω g).card
        = ∑ b ∈ innerBoundary S Ω,
            ((massTransportSet Ω g).filter fun x ↦ firstExit S Ω hS g x = b).card := hfib
    _ ≤ ∑ _b ∈ innerBoundary S Ω, Group.wordLength (S : Set G) g :=
        Finset.sum_le_sum fun b _ ↦ card_filter_firstExit_eq_le hS g b
    _ = Group.wordLength (S : Set G) g * (innerBoundary S Ω).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Ray set $R_x^r(\Omega) = \{(x, g) : g \in B_S(r),\, x g \notin \Omega\}$. -/
noncomputable def rays (S Ω : Finset G) (x : G) (r : ℝ) : Finset (G × G) :=
  by
    classical
    exact ((wordBallReal S r).filter fun g ↦ x * g ∉ Ω).map
      ⟨fun g ↦ (x, g), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Definitional unfolding of `rays`. -/
lemma rays_def (S Ω : Finset G) (x : G) (r : ℝ) :
    rays S Ω x r =
      by
        classical
        exact ((wordBallReal S r).filter fun g ↦ x * g ∉ Ω).map
          ⟨fun g ↦ (x, g), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

/-- Membership characterization for `rays S Ω x r`. -/
@[simp, grind =] lemma mem_rays_iff {S Ω : Finset G} {x : G} {r : ℝ}
    {p : G × G} :
    p ∈ rays S Ω x r ↔ p.1 = x ∧ p.2 ∈ wordBallReal S r ∧ x * p.2 ∉ Ω := by
  classical
  rcases p with ⟨a, g⟩
  rw [rays_def, Finset.mem_map]
  exact ⟨fun ⟨b, hb, hab⟩ ↦ by
      rw [Finset.mem_filter] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact ⟨rfl, hb.1, hb.2⟩,
    fun ⟨ha, hg1, hg2⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨hg1, hg2⟩, Prod.ext ha.symm rfl⟩⟩

/-- Cardinality of `rays S Ω x r`. -/
lemma card_rays (S Ω : Finset G) (x : G) (r : ℝ) :
    (rays S Ω x r).card =
      by classical exact ((wordBallReal S r).filter fun g ↦ x * g ∉ Ω).card := by
  classical
  rw [rays_def, Finset.card_map]

/-- Rays rooted at distinct elements `x ≠ y` are disjoint. -/
lemma disjoint_rays (S Ω : Finset G) {x y : G} (hxy : x ≠ y) (r : ℝ) :
    Disjoint (rays S Ω x r) (rays S Ω y r) := by
  rw [Finset.disjoint_left]
  intro p hpx hpy
  exact hxy ((mem_rays_iff.mp hpx).1.symm.trans (mem_rays_iff.mp hpy).1)

/-- Double-counting identity:
`∑ x ∈ Ω, |R_x^r(Ω)| = ∑ g ∈ B_S(r), |Ω_g|`. -/
lemma lemmatwocount (S Ω : Finset G) (r : ℝ) :
    ∑ x ∈ Ω, (rays S Ω x r).card = ∑ g ∈ wordBallReal S r, (massTransportSet Ω g).card := by
  classical
  simp only [card_rays, massTransportSet_def, Finset.card_filter]
  convert Finset.sum_comm

/-- Lower bound on `|R_x^r(Ω)|` whenever `|B_S(r)| ≥ (1 + α) |Ω|`. -/
lemma lemma35 {S Ω : Finset G} {α r : ℝ}
    (hcard : (1 + α) * (Ω.card : ℝ) ≤ ((wordBallReal S r).card : ℝ)) (x : G) :
    α * (Ω.card : ℝ) ≤ ((rays S Ω x r).card : ℝ) := by
  classical
  let B := (wordBallReal S r).image fun g ↦ x * g
  have hB_card : B.card = (wordBallReal S r).card :=
    Finset.card_image_of_injective _ (mul_right_injective x)
  have hin_le : (B.filter (· ∈ Ω)).card ≤ Ω.card :=
    Finset.card_le_card fun _ hy ↦ (Finset.mem_filter.mp hy).2
  have hout_eq : (B.filter (· ∉ Ω)).card = (rays S Ω x r).card := by
    rw [card_rays]
    have hfilt : B.filter (· ∉ Ω) =
        ((wordBallReal S r).filter fun g ↦ x * g ∉ Ω).image fun g ↦ x * g := by
      simpa only [B, Function.comp_def] using
        Finset.filter_image (p := fun y ↦ y ∉ Ω) (f := fun g ↦ x * g) (s := wordBallReal S r)
    rw [hfilt]
    exact Finset.card_image_of_injective _ (mul_right_injective x)
  have hpart : B.card = (B.filter (· ∈ Ω)).card + (B.filter (· ∉ Ω)).card :=
    (Finset.card_filter_add_card_filter_not (· ∈ Ω) (s := B)).symm
  have hnat : (wordBallReal S r).card ≤ Ω.card + (rays S Ω x r).card := by
    rw [← hB_card, hpart, hout_eq]
    exact Nat.add_le_add_right hin_le _
  have hreal : ((wordBallReal S r).card : ℝ) ≤ (Ω.card : ℝ) + ((rays S Ω x r).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Lower bound on `|R_x^r(Ω)|` at `r = Φ_S[(1 + α)|Ω|]` in terms of `|B_S(r - ε)|`. -/
lemma lemmaconclude {S Ω : Finset G} {α : ℝ} (hα : 0 ≤ α)
    (hfin : growthInverse S ((1 + α) * (Ω.card : ℝ)) < ⊤) {ε : ℝ} (hε : 0 < ε) (x : G) :
    let r := (growthInverse S ((1 + α) * (Ω.card : ℝ))).toNat
    α / (1 + α) * ((wordBallReal S ((r : ℝ) - ε)).card : ℝ) ≤ ((rays S Ω x (r : ℝ)).card : ℝ) := by
  intro r
  have hr : growthInverse S ((1 + α) * (Ω.card : ℝ)) = (r : ℕ∞) :=
    (ENat.natCast_toNat hfin.ne).symm
  have hlt : (1 + α) * (Ω.card : ℝ) < (Group.wordGrowth S r : ℝ) :=
    lt_wordGrowth_of_growthInverse_eq hr
  have hle_ball : (1 + α) * (Ω.card : ℝ) ≤ ((wordBallReal S (r : ℝ)).card : ℝ) := by
    rw [card_wordBallReal_natCast]
    exact hlt.le
  have h35 : α * (Ω.card : ℝ) ≤ ((rays S Ω x (r : ℝ)).card : ℝ) :=
    lemma35 hle_ball x
  have hv_nonneg : 0 ≤ (1 + α) * (Ω.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hsub : ((wordBallReal S ((r : ℝ) - ε)).card : ℝ) ≤ (1 + α) * (Ω.card : ℝ) :=
    card_wordBallReal_sub_le_of_growthInverse_eq hr hε hv_nonneg
  have h1α_pos : 0 < 1 + α := by linarith
  calc
    α / (1 + α) * ((wordBallReal S ((r : ℝ) - ε)).card : ℝ)
        ≤ α / (1 + α) * ((1 + α) * (Ω.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub (div_nonneg hα h1α_pos.le)
    _ = α * (Ω.card : ℝ) := by
          rw [← mul_assoc, div_mul_cancel₀ _ h1α_pos.ne']
    _ ≤ ((rays S Ω x (r : ℝ)).card : ℝ) := h35

end MassTransport

end Papers.arxiv_2211_03227
