module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Semidirect Product Key Exchange: the State of Play",
   arXiv:2202.05178v1, https://arxiv.org/abs/2202.05178v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05178.Semidirect
public import Papers.arxiv_2202_05178.Platforms
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.CharP.Lemmas

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Faithful Representations and the Dimension Attack

This module formalizes Sections 3.2 and 3.3 of
*Semidirect Product Key Exchange: the State of Play* (`arXiv:2202.05178v1`, `main.tex:127-148`):

- **Section 3.2 (`main.tex:127-129`)**: Faithful matrix representations of finite groups into
  `GL_n(K)` (`cayley_faithful_group_rep`) and of finite semigroups into `M_n(K)`
  (`cayley_faithful_semigroup_rep`) via Cayley's theorem and its semigroup analogue.
- **Section 3.3 (`main.tex:130-148`)**:
  - Maximal linearly independent prefix spanning all SDPKE exchange values in any
    finite-dimensional `K`-algebra (`dimension_attack_spanning_prefix`).
  - The Dimension Attack key-recovery identity (`dimension_attack_key_recovery`,
    `dimension_attack_breaks_sdpke`).
  - The authors' original observation (`main.tex:147`): the Dimension Attack breaks the
    Moldenhauer-Rosenberger (MR) public-key encryption scheme by recovering the blinding factor
    `K` and plaintext `m` from public data (`dimension_attack_breaks_mr`,
    `dimension_attack_breaks_mr_gl`).
  - Janusz's faithful representation dimension lower bound (`main.tex:145`): over a field `K`
    of prime characteristic `p`, any faithful representation of a group containing an element
    of order `p^n` (`n ≥ 1`) into `GL_d(K)` satisfies `1 + p^(n - 1) ≤ d`
    (`janusz_faithful_rep_dim_lower_bound`), giving `1 + p ≤ d` for `FreeNilpotentPGroup r p c`
    (`freeNilpotentPGroup_rep_dim_lower_bound`).
-/

public section

namespace Papers.arxiv_2202_05178

/-! ### Section 3.2: Faithful Matrix Representations (`main.tex:127-129`) -/

/-- Left-regular permutation matrix `P(g)_{i,j} = [i = g * j]` for a group `G`. -/
private def leftRegMatrix {G K : Type*} [Mul G] [DecidableEq G] [Zero K] [One K]
    (g : G) : Matrix G G K :=
  Matrix.of fun i j ↦ if i = g * j then 1 else 0

private theorem leftRegMatrix_one {G K : Type*} [Monoid G] [DecidableEq G] [Zero K] [One K] :
    (leftRegMatrix (1 : G) : Matrix G G K) = 1 := by
  ext i j
  simp [leftRegMatrix, Matrix.one_apply]

private theorem leftRegMatrix_mul {G K : Type*} [Semigroup G] [Fintype G] [DecidableEq G]
    [Semiring K] (g h : G) :
    (leftRegMatrix (g * h) : Matrix G G K) = leftRegMatrix g * leftRegMatrix h := by
  ext i j
  simp only [leftRegMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (h * j)]
  · simp [mul_assoc]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ (h * j)) hmem

/-- Cayley's faithful matrix representation of a finite group `G` into `GL_G(K)` over any
commutative ring `K` (`main.tex:128`). -/
def cayleyGroupRep {G K : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing K] :
    G →* Matrix.GeneralLinearGroup G K where
  toFun g :=
    { val := leftRegMatrix g
      inv := leftRegMatrix g⁻¹
      val_inv := by rw [← leftRegMatrix_mul, mul_inv_cancel, leftRegMatrix_one]
      inv_val := by rw [← leftRegMatrix_mul, inv_mul_cancel, leftRegMatrix_one] }
  map_one' := by
    ext i j
    exact congrFun (congrFun (leftRegMatrix_one (G := G) (K := K)) i) j
  map_mul' g h := by
    ext i j
    exact congrFun (congrFun (leftRegMatrix_mul (K := K) g h) i) j

/-- Every finite group `G` admits a faithful representation into `GL_{|G|}(K)` over any
nontrivial commutative ring `K` (`main.tex:128`). -/
theorem cayley_faithful_group_rep (G K : Type*) [Group G] [Fintype G] [CommRing K]
    [Nontrivial K] :
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin (Fintype.card G)) K, Function.Injective ρ := by
  classical
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let reindexGL : Matrix.GeneralLinearGroup G K ≃*
      Matrix.GeneralLinearGroup (Fin (Fintype.card G)) K :=
    Units.mapEquiv (Matrix.reindexRingEquiv K e).toMulEquiv
  refine ⟨reindexGL.toMonoidHom.comp (cayleyGroupRep (G := G) (K := K)), ?_⟩
  refine reindexGL.injective.comp ?_
  intro g₁ g₂ h
  have h1 : (leftRegMatrix g₁ : Matrix G G K) g₁ 1 = (leftRegMatrix g₂ : Matrix G G K) g₁ 1 :=
    congrArg (fun u : Matrix.GeneralLinearGroup G K ↦ u.val g₁ 1) h
  simp only [leftRegMatrix, Matrix.of_apply, mul_one, ↓reduceIte] at h1
  by_contra hne
  simp only [hne, ↓reduceIte] at h1
  exact one_ne_zero h1

/-- Left action of a semigroup `S` on `Option S` (with `none` acting as an adjoined identity). -/
private def semigroupOptionAct {S : Type*} [Semigroup S] (s : S) : Option S → Option S
  | none => some s
  | some t => some (s * t)

private theorem semigroupOptionAct_mul {S : Type*} [Semigroup S] (s₁ s₂ : S) (u : Option S) :
    semigroupOptionAct (s₁ * s₂) u = semigroupOptionAct s₁ (semigroupOptionAct s₂ u) := by
  cases u with
  | none => rfl
  | some t =>
    simp only [semigroupOptionAct, mul_assoc]

/-- Left-regular matrix representation of a finite semigroup `S` on `Option S` (`main.tex:128`). -/
def cayleySemigroupRep {S K : Type*} [Semigroup S] [Fintype S] [DecidableEq S] [Semiring K] :
    S →ₙ* Matrix (Option S) (Option S) K where
  toFun s := Matrix.of fun u v ↦ if u = semigroupOptionAct s v then 1 else 0
  map_mul' s₁ s₂ := by
    ext u v
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (semigroupOptionAct s₂ v)]
    · simp [semigroupOptionAct_mul]
    · intro w _ hw
      simp [hw]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Semigroup analogue of Cayley's theorem (`main.tex:128`): every finite semigroup `S` admits
a faithful matrix representation into `M_{|S| + 1}(K)` over any nontrivial semiring `K`. -/
theorem cayley_faithful_semigroup_rep (S K : Type*) [Semigroup S] [Fintype S] [Semiring K]
    [Nontrivial K] :
    ∃ ρ : S →ₙ* Matrix (Fin (Fintype.card S + 1)) (Fin (Fintype.card S + 1)) K,
      Function.Injective ρ := by
  classical
  let e : Option S ≃ Fin (Fintype.card S + 1) :=
    (Fintype.equivFin (Option S)).trans (finCongr (Fintype.card_option))
  let reindexM : Matrix (Option S) (Option S) K ≃+*
      Matrix (Fin (Fintype.card S + 1)) (Fin (Fintype.card S + 1)) K :=
    Matrix.reindexRingEquiv K e
  refine ⟨reindexM.toRingHom.toMonoidHom.toMulHom.comp (cayleySemigroupRep (S := S) (K := K)), ?_⟩
  intro s₁ s₂ h
  have h' : cayleySemigroupRep (S := S) (K := K) s₁ = cayleySemigroupRep (S := S) (K := K) s₂ :=
    reindexM.injective h
  have h1 : (cayleySemigroupRep (S := S) (K := K) s₁) (some s₁) none =
      (cayleySemigroupRep (S := S) (K := K) s₂) (some s₁) none :=
    congrFun (congrFun h' (some s₁)) none
  simp only [cayleySemigroupRep, MulHom.coe_mk, Matrix.of_apply, semigroupOptionAct,
    ↓reduceIte] at h1
  by_contra hne
  have hne' : (some s₁ : Option S) ≠ some s₂ := fun hs ↦ hne (Option.some.inj hs)
  simp only [hne', ↓reduceIte] at h1
  exact one_ne_zero h1

/-! ### Section 3.3: The Dimension Attack (`main.tex:130-148`) -/

/-- Helper: iterating a `K`-algebra endomorphism `φ : V →ₐ[K] V` is additive and `K`-homogeneous. -/
private theorem algHom_iterate_sum {K V ι : Type*} [CommSemiring K] [Semiring V] [Algebra K V]
    (φ : V →ₐ[K] V) (y : ℕ) (s : Finset ι) (f : ι → V) :
    (φ.toMonoidHom^[y]) (∑ i ∈ s, f i) = ∑ i ∈ s, (φ.toMonoidHom^[y]) (f i) := by
  induction y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change φ (∑ i ∈ s, (φ.toMonoidHom^[m]) (f i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Function.iterate_succ_apply' φ.toMonoidHom m (f i)).symm

private theorem algHom_iterate_smul {K V : Type*} [CommSemiring K] [Semiring V] [Algebra K V]
    (φ : V →ₐ[K] V) (y : ℕ) (c : K) (v : V) :
    (φ.toMonoidHom^[y]) (c • v) = c • (φ.toMonoidHom^[y]) v := by
  induction y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change φ (c • (φ.toMonoidHom^[m]) v) = c • (φ.toMonoidHom^[m + 1]) v
    rw [map_smul, Function.iterate_succ_apply']
    rfl

/-- Maximal linearly independent prefix theorem (`main.tex:132-133`): in any finite-dimensional
`K`-algebra `V` with `g ∈ V` and `φ : V →ₐ[K] V`, there exists `k ≤ finrank K V` such that
`{a_0, ..., a_{k-1}}` is linearly independent and spans every SDPKE exchange value `a_x` (`x ∈ ℕ`).
-/
theorem dimension_attack_spanning_prefix {K V : Type*} [Field K] [Ring V] [Algebra K V]
    [FiniteDimensional K V] (g : V) (φ : V →ₐ[K] V) :
    ∃ k : ℕ, k ≤ Module.finrank K V ∧
      LinearIndependent K (fun i : Fin k ↦ sdpkePower g φ.toMonoidHom i.val) ∧
      ∀ x : ℕ, ∃ η : Fin k → K,
        sdpkePower g φ.toMonoidHom x = ∑ i : Fin k, η i • sdpkePower g φ.toMonoidHom i.val := by
  classical
  let a : ℕ → V := fun n ↦ sdpkePower g φ.toMonoidHom n
  have hex : ∃ m : ℕ, ¬ LinearIndependent K (fun i : Fin m ↦ a i.val) := by
    refine ⟨Module.finrank K V + 1, fun hli ↦ ?_⟩
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  let m := Nat.find hex
  have hm_not : ¬ LinearIndependent K (fun i : Fin m ↦ a i.val) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_not
    exact hm_not (linearIndependent_empty_type)
  let k := m - 1
  have hmk : m = k + 1 := by omega
  have hli_k : LinearIndependent K (fun i : Fin k ↦ a i.val) := by
    by_contra hnot
    have := Nat.find_min hex (show k < m by omega)
    exact this hnot
  have hle : k ≤ Module.finrank K V := by
    have := hli_k.fintype_card_le_finrank
    simpa only [Fintype.card_fin] using this
  let W : Submodule K V := Submodule.span K (Set.range fun i : Fin k ↦ a i.val)
  have hak_mem : a k ∈ W := by
    by_contra hnotmem
    apply hm_not
    rw [hmk]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      have hak_eq : a k =
          ∑ j : Fin k, (-(c (Fin.last k))⁻¹ * c j.castSucc) • a j.val := by
        have h1 : c (Fin.last k) • a k = -(∑ j : Fin k, c j.castSucc • a j.val) :=
          eq_neg_of_add_eq_zero_right hc
        calc
          a k = (c (Fin.last k))⁻¹ • (c (Fin.last k) • a k) := by
                rw [inv_smul_smul₀ hne]
          _ = (c (Fin.last k))⁻¹ • (-(∑ j : Fin k, c j.castSucc • a j.val)) := by rw [h1]
          _ = ∑ j : Fin k, (-(c (Fin.last k))⁻¹ * c j.castSucc) • a j.val := by
                rw [smul_neg, ← neg_smul, Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [smul_smul]
      apply hnotmem
      rw [hak_eq]
      exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hlast, zero_smul, add_zero] at hc
    have hinit : ∀ j : Fin k, c j.castSucc = 0 :=
      (Fintype.linearIndependent_iff.mp hli_k) (fun j ↦ c j.castSucc) hc
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · exact hinit
  let T : V →ₗ[K] V :=
    { toFun := fun v ↦ φ v * g
      map_add' := fun u v ↦ by rw [map_add, add_mul]
      map_smul' := fun c v ↦ by simp [map_smul] }
  have hTa : ∀ n : ℕ, T (a n) = a (n + 1) := fun n ↦ (sdpkePower_succ g φ.toMonoidHom n).symm
  have hW_inv : ∀ v ∈ W, T v ∈ W := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      rw [hTa i.val]
      by_cases hi : i.val + 1 < k
      · exact Submodule.subset_span ⟨⟨i.val + 1, hi⟩, rfl⟩
      · have heq : i.val + 1 = k := by omega
        rw [heq]
        exact hak_mem
    · simp [W.zero_mem]
    · intro x y _ _ hx hy
      rw [map_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact W.smul_mem c hx
  have hall : ∀ x : ℕ, a x ∈ W := by
    intro x
    induction x with
    | zero =>
      by_cases hk0 : k = 0
      · simpa [hk0] using hak_mem
      · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    | succ n ih =>
      rw [← hTa n]
      exact hW_inv (a n) ih
  refine ⟨k, hle, hli_k, fun x ↦ ?_⟩
  rcases (Submodule.mem_span_range_iff_exists_fun K).mp (hall x) with ⟨η, hη⟩
  exact ⟨η, hη.symm⟩

/-- Dimension Attack key-recovery identity (`main.tex:135-138`):
if `a_x = ∑_{i} η_i • a_i`, then the shared secret key `K = φ^y(a_x) * a_y` equals
`∑_{i} η_i • (φ^i(a_y) * a_i)`, which depends only on public data `(g, φ, a_x, a_y)` and `η`. -/
theorem dimension_attack_key_recovery {K V : Type*} [Field K] [Ring V] [Algebra K V]
    (g : V) (φ : V →ₐ[K] V) {m : ℕ} (η : Fin m → K) {x : ℕ}
    (hcomb : sdpkePower g φ.toMonoidHom x =
      ∑ i : Fin m, η i • sdpkePower g φ.toMonoidHom i.val)
    (y : ℕ) :
    (φ.toMonoidHom^[y]) (sdpkePower g φ.toMonoidHom x) * sdpkePower g φ.toMonoidHom y =
      ∑ i : Fin m, η i •
        ((φ.toMonoidHom^[i.val]) (sdpkePower g φ.toMonoidHom y) *
          sdpkePower g φ.toMonoidHom i.val) := by
  calc
    (φ.toMonoidHom^[y]) (sdpkePower g φ.toMonoidHom x) * sdpkePower g φ.toMonoidHom y
        = (φ.toMonoidHom^[y]) (∑ i : Fin m, η i • sdpkePower g φ.toMonoidHom i.val) *
            sdpkePower g φ.toMonoidHom y := by rw [hcomb]
    _ = (∑ i : Fin m, η i • (φ.toMonoidHom^[y]) (sdpkePower g φ.toMonoidHom i.val)) *
          sdpkePower g φ.toMonoidHom y := by
          rw [algHom_iterate_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact algHom_iterate_smul φ y (η i) _
    _ = ∑ i : Fin m, η i •
          ((φ.toMonoidHom^[y]) (sdpkePower g φ.toMonoidHom i.val) *
            sdpkePower g φ.toMonoidHom y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_mul_assoc]
    _ = ∑ i : Fin m, η i •
          ((φ.toMonoidHom^[i.val]) (sdpkePower g φ.toMonoidHom y) *
            sdpkePower g φ.toMonoidHom i.val) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sdpke_key_agreement g φ.toMonoidHom y i.val]

/-- Full Dimension Attack against SDPKE over any finite-dimensional `K`-algebra
(`main.tex:132-139`): there exists a linearly independent prefix of length `k ≤ finrank K V` whose
public linear expression for Alice's message `A = a_x` recovers the exact shared key `K` for every
Bob exponent `y`. -/
theorem dimension_attack_breaks_sdpke {K V : Type*} [Field K] [Ring V] [Algebra K V]
    [FiniteDimensional K V] (g : V) (φ : V →ₐ[K] V) (x : ℕ) :
    ∃ (k : ℕ) (η : Fin k → K), k ≤ Module.finrank K V ∧
      sdpkePower g φ.toMonoidHom x = ∑ i : Fin k, η i • sdpkePower g φ.toMonoidHom i.val ∧
      ∀ y : ℕ,
        (φ.toMonoidHom^[x]) (sdpkePower g φ.toMonoidHom y) * sdpkePower g φ.toMonoidHom x =
          ∑ i : Fin k, η i •
            ((φ.toMonoidHom^[i.val]) (sdpkePower g φ.toMonoidHom y) *
              sdpkePower g φ.toMonoidHom i.val) := by
  rcases dimension_attack_spanning_prefix g φ with ⟨k, hle, _, hspan⟩
  rcases hspan x with ⟨η, hη⟩
  refine ⟨k, η, hle, hη, fun y ↦ ?_⟩
  rw [sdpke_key_agreement g φ.toMonoidHom x y]
  exact dimension_attack_key_recovery g φ η hη y

/-- Helper: equivariance of `sdpkePower` along a multiplicative embedding `ι : G →* V` intertwining
`φ : G →* G` and `φV : V →ₐ[K] V`. -/
private theorem map_sdpkePower {G V : Type*} [Monoid G] [Monoid V]
    (ι : G →* V) (φ : G →* G) (φV : V →* V) (hext : ∀ u : G, φV (ι u) = ι (φ u))
    (g : G) (n : ℕ) :
    ι (sdpkePower g φ n) = sdpkePower (ι g) φV n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sdpkePower_succ, sdpkePower_succ, map_mul, ← hext, ih]

private theorem map_iterate {G V : Type*} (ι : G → V) (φ : G → G) (φV : V → V)
    (hext : ∀ u : G, φV (ι u) = ι (φ u)) (k : ℕ) (u : G) :
    (φV^[k]) (ι u) = ι ((φ^[k]) u) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hext]

/-- Original observation (`main.tex:147`): the Dimension Attack breaks the MR public-key encryption
scheme whenever the platform group `G` embeds multiplicatively into a finite-dimensional
`K`-algebra `V` and `φ` extends to a `K`-algebra endomorphism `φV` of `V`. From public key `a`
alone one obtains coefficients `η` such that for any ciphertext `(c₁, c₂) = mrEncrypt g φ a r m`,
the publicly computed sum recovers the blinding factor `K` and uniquely determines `m` via
`K_rec * ι m = ι c₂`. -/
theorem dimension_attack_breaks_mr {K V G : Type*} [Field K] [Ring V] [Algebra K V]
    [FiniteDimensional K V] [Group G] (ι : G →* V) (g : G) (φ : G →* G) (φV : V →ₐ[K] V)
    (hext : ∀ u : G, φV (ι u) = ι (φ u)) (n : ℕ) :
    let a := mrPublicKey g φ n
    ∃ (k : ℕ) (η : Fin k → K), k ≤ Module.finrank K V ∧
      ι a = ∑ i : Fin k, η i • sdpkePower (ι g) φV.toMonoidHom i.val ∧
      ∀ (r : ℕ) (m : G),
        let ct := mrEncrypt g φ a r m
        let Krec : V :=
          ∑ i : Fin k, η i •
            ((φV.toMonoidHom^[i.val]) (ι ct.1) * sdpkePower (ι g) φV.toMonoidHom i.val)
        Krec = ι ((φ^[n]) ct.1 * a) ∧ Krec * ι m = ι ct.2 := by
  intro a
  rcases dimension_attack_breaks_sdpke (ι g) φV n with ⟨k, η, hle, hη, hrec⟩
  have ha : ι a = sdpkePower (ι g) φV.toMonoidHom n := by
    dsimp only [a]
    rw [mrPublicKey_eq]
    exact map_sdpkePower ι φ φV.toMonoidHom hext g n
  refine ⟨k, η, hle, ha.trans hη, fun r m ↦ ?_⟩
  intro ct Krec
  have hc1 : ι ct.1 = sdpkePower (ι g) φV.toMonoidHom r := by
    dsimp only [ct]
    rw [mrEncrypt_fst]
    exact map_sdpkePower ι φ φV.toMonoidHom hext g r
  have hK : Krec = ι ((φ^[n]) ct.1 * a) := by
    dsimp only [Krec]
    rw [hc1, ← hrec r, ← hc1, ← ha, map_mul, map_iterate ι φ φV.toMonoidHom hext n ct.1]
  refine ⟨hK, ?_⟩
  rw [hK, ← map_mul]
  congr 1
  dsimp only [ct, a]
  rw [mrEncrypt_fst, mrEncrypt_snd, mrPublicKey_eq, sdpke_key_agreement g φ n r]

/-- Concrete specialization of `dimension_attack_breaks_mr` to `GL(d, K) ⊆ M_d(K)` with conjugation
(`main.tex:96`, `147`): the recovered matrix `Krec` is invertible and `Krec⁻¹ * c₂ = m`. -/
theorem dimension_attack_breaks_mr_gl {K : Type*} [Field K] {d : ℕ}
    (H g : Matrix.GeneralLinearGroup (Fin d) K) (n : ℕ) :
    let φ : Matrix.GeneralLinearGroup (Fin d) K →* Matrix.GeneralLinearGroup (Fin d) K :=
      (MulAut.conj H⁻¹).toMonoidHom
    let φM : Matrix (Fin d) (Fin d) K →ₐ[K] Matrix (Fin d) (Fin d) K :=
      (conjAlgAut (R := K) H).toAlgHom
    let a := mrPublicKey g φ n
    ∃ (k : ℕ) (η : Fin k → K), k ≤ d * d ∧
      ∀ (r : ℕ) (m : Matrix.GeneralLinearGroup (Fin d) K),
        let ct := mrEncrypt g φ a r m
        let Krec : Matrix (Fin d) (Fin d) K :=
          ∑ i : Fin k, η i •
            ((φM.toMonoidHom^[i.val]) ct.1.val * sdpkePower g.val φM.toMonoidHom i.val)
        Krec = ((φ^[n]) ct.1 * a).val ∧
          ∃ Kunit : Matrix.GeneralLinearGroup (Fin d) K,
            Kunit.val = Krec ∧ (Kunit⁻¹).val * ct.2.val = m.val := by
  intro φ φM a
  let ι : Matrix.GeneralLinearGroup (Fin d) K →* Matrix (Fin d) (Fin d) K :=
    Units.coeHom (Matrix (Fin d) (Fin d) K)
  have hext : ∀ u : Matrix.GeneralLinearGroup (Fin d) K, φM (ι u) = ι (φ u) := by
    intro u
    simp [φ, φM, ι, conjAlgAut_apply, mul_assoc]
  rcases dimension_attack_breaks_mr ι g φ φM hext n with ⟨k, η, hle, _, hrec⟩
  have hfin : Module.finrank K (Matrix (Fin d) (Fin d) K) = d * d := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  refine ⟨k, η, hfin ▸ hle, fun r m ↦ ?_⟩
  intro ct Krec
  have hpair := hrec r m
  refine ⟨hpair.1, (φ^[n]) ct.1 * a, hpair.1.symm, ?_⟩
  have hdec := mr_decryption_correct g φ n r m
  rw [mrDecrypt_eq] at hdec
  exact congrArg Units.val hdec

/-! ### Janusz's Faithful Representation Dimension Lower Bound (`main.tex:145`) -/

/-- Janusz's lower bound (`main.tex:145`): over a field `K` of prime characteristic `p`, any
faithful representation `ρ : G →* GL_d(K)` of a group `G` containing an element `g` of order
`p^n` (`n ≥ 1`) has dimension `d ≥ 1 + p^(n - 1)`. -/
theorem janusz_faithful_rep_dim_lower_bound {K G : Type*} [Field K] [Group G]
    {p n d : ℕ} [Fact p.Prime] [CharP K p] {g : G}
    (hn : 1 ≤ n) (hord : orderOf g = p ^ n)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) K) (hinj : Function.Injective ρ) :
    1 + p ^ (n - 1) ≤ d := by
  let A : Matrix (Fin d) (Fin d) K := (ρ g).val
  have hApn : A ^ (p ^ n) = 1 := by
    have h1 : (ρ g) ^ (p ^ n) = 1 := by
      rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
    exact congrArg Units.val h1
  have hApnm1 : A ^ (p ^ (n - 1)) ≠ 1 := by
    intro heq
    have h1 : (ρ g) ^ (p ^ (n - 1)) = 1 := Units.ext heq
    rw [← map_pow] at h1
    have hg1 : g ^ (p ^ (n - 1)) = 1 := hinj (h1.trans (map_one ρ).symm)
    have hdvd : p ^ n ∣ p ^ (n - 1) := hord ▸ orderOf_dvd_of_pow_eq_one hg1
    have hlt : p ^ (n - 1) < p ^ n :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
    exact absurd (Nat.le_of_dvd (Nat.pow_pos (Fact.out : p.Prime).pos) hdvd) (by omega)
  let q : Polynomial K := Polynomial.X - 1
  have hq_pow : ∀ k : ℕ, q ^ (p ^ k) = Polynomial.X ^ (p ^ k) - 1 := by
    intro k
    dsimp only [q]
    rw [sub_pow_char_pow, one_pow]
  have haeval_zero : Polynomial.aeval A (q ^ (p ^ n)) = 0 := by
    rw [hq_pow n, map_sub, map_pow, Polynomial.aeval_X, map_one, hApn, sub_self]
  have haeval_ne : Polynomial.aeval A (q ^ (p ^ (n - 1))) ≠ 0 := by
    rw [hq_pow (n - 1), map_sub, map_pow, Polynomial.aeval_X, map_one]
    exact sub_ne_zero.mpr hApnm1
  have hdvd_pow : minpoly K A ∣ q ^ (p ^ n) := minpoly.dvd K A haeval_zero
  have hq_prime : Prime q := by
    have hirr : Irreducible (Polynomial.X - Polynomial.C (1 : K)) :=
      Polynomial.irreducible_X_sub_C 1
    have hq_eq : q = Polynomial.X - Polynomial.C (1 : K) := by simp [q]
    rw [hq_eq]
    exact hirr.prime
  rcases (dvd_prime_pow hq_prime (p ^ n)).mp hdvd_pow with ⟨m, _, hassoc⟩
  have hmin_ne : minpoly K A ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Matrix.charpoly_monic A).ne_zero (Matrix.minpoly_dvd_charpoly A)
  have hdeg_m : (minpoly K A).natDegree = m := by
    have hdeg_eq : (minpoly K A).natDegree = (q ^ m).natDegree :=
      le_antisymm
        (Polynomial.natDegree_le_of_dvd hassoc.dvd (pow_ne_zero m hq_prime.ne_zero))
        (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd hmin_ne)
    have hqm : (q ^ m).natDegree = m := by
      have hq_monic : q.Monic := by
        simpa [q] using Polynomial.monic_X_sub_C (1 : K)
      rw [hq_monic.natDegree_pow]
      have hq_deg : q.natDegree = 1 := by
        simpa [q] using Polynomial.natDegree_X_sub_C (1 : K)
      rw [hq_deg, mul_one]
    exact hdeg_eq.trans hqm
  have hm_le_d : m ≤ d := by
    have hdvd_char : minpoly K A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
    have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hdvd_char hchar_ne
    rw [hdeg_m, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hle
    exact hle
  have hlt_m : p ^ (n - 1) < m := by
    by_contra hle
    have hle' : m ≤ p ^ (n - 1) := by omega
    have hdvd_small : minpoly K A ∣ q ^ (p ^ (n - 1)) :=
      hassoc.dvd.trans (pow_dvd_pow q hle')
    exact haeval_ne ((minpoly.dvd_iff).mp hdvd_small)
  omega

/-- Application of Janusz's lower bound to the free nilpotent `p`-group platform of Section 2.2
(`main.tex:100`, `145`): any faithful representation of `FreeNilpotentPGroup r p c` (`r ≥ 1`,
`c ≥ 1`, `p` prime) over a field `K` of characteristic `p` has dimension at least `1 + p`. -/
theorem freeNilpotentPGroup_rep_dim_lower_bound {K : Type*} [Field K]
    {r p c d : ℕ} [Fact p.Prime] [CharP K p] (hr : 0 < r) (hc : 1 ≤ c)
    (ρ : FreeNilpotentPGroup r p c →* Matrix.GeneralLinearGroup (Fin d) K)
    (hinj : Function.Injective ρ) :
    1 + p ≤ d := by
  rcases freeNilpotentPGroup_exists_orderOf_sq hr hc (Fact.out : p.Prime).one_le with ⟨x, hord⟩
  have h := janusz_faithful_rep_dim_lower_bound (K := K) (n := 2) (by decide) hord ρ hinj
  simpa using h

end Papers.arxiv_2202_05178
