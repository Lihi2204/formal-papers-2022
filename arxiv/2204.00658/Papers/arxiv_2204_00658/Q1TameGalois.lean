module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658 (v1),
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.Q1GaloisTheory

import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-!
# Tame Galois Groups and Profinite Inverse Limits over $\mathbb{Q}_1$

Continuation of `Papers.arxiv_2204_00658.Q1GaloisTheory` formalizing monoid-endomorphism
rigidity, Proposition A.4 (`prop:Galtr`), joint tame Galois groups over $\mathbb{Q}_1$, and
profinite inverse limits from Appendix A.3 (`app:q1-galois`, lines 1393--1454) of Xavier Caruso,
Agnès David, and Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?*
(`arXiv:2204.00658v1`), under standard Lean axioms.

## Main declarations

- `monoidHom_rat_eq_id_of_fixes_int`, `monoidHom_int_eq_id_of_fixes_nsmul`,
  `q1Tr_algebraEndo_eq_id`: rigidity of monoid endomorphisms of $\varpi^{\mathbb{Q}}$ and
  $\eta^{\mathbb{Z}}$.
- `KnMonoid`, `Q1nSubmonoid`, `sigmaSharp`, `GalKnOverQ1n`, `galKnOverQ1n_mulEquiv`,
  `galKnOverQ1n_eq_zpowers`, `card_galKnOverQ1n`: Proposition A.4 (`prop:Galtr`),
  $\mathrm{Gal}(K_n/\mathbb{Q}_{1^n}) \simeq \mathbb{Z}/n\mathbb{Z}$.
- `frobPermKn`, `commute_frobPermKn_sigmaSharp`, `GalKnOverQ1`, `galKnOverQ1_mulEquiv`,
  `card_galKnOverQ1`: joint Galois group
  $\mathrm{Gal}(K_n/\mathbb{Q}_1) \simeq (\mathbb{Z}/n\mathbb{Z})^2$.
- `knMonoidEmbed`, `galKnOverQ1nRes`, `knProjFst`, `galKnOverQ1nToQ1`, `galKnOverQ1Res`,
  `InvLimitGalTrOverUr`, `InvLimitGalTr`, `invLimitGalTrOverUr_mulEquiv_zHat`,
  `invLimitGalTr_mulEquiv_zHatProd`, `q1TameGalois_nonvacuity`: geometric restriction maps,
  profinite inverse limits $\hat{\mathbb{Z}}$ and $\hat{\mathbb{Z}}^2$, and non-vacuity witness.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658v1`):
  Appendix A.3 (`app:q1-galois`, lines 1393--1454).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_00658

/-! ### Rigidity of monoid endomorphisms of $\varpi^{\mathbb{Q}}$ and $\eta^{\mathbb{Z}}$ -/

/-- Any monoid endomorphism of $\varpi^{\mathbb{Q}}$ fixing $\varpi^{\mathbb{Z}}$ is the
identity. -/
theorem monoidHom_rat_eq_id_of_fixes_int (f : Multiplicative ℚ →* Multiplicative ℚ)
    (h : ∀ k : ℤ, f (Multiplicative.ofAdd (k : ℚ)) = Multiplicative.ofAdd (k : ℚ)) :
    f = MonoidHom.id _ := MonoidHom.ext fun v ↦ by
  let q : ℚ := v.toAdd
  have hq : v ^ q.den = Multiplicative.ofAdd (q.num : ℚ) :=
    Multiplicative.toAdd.injective (by simp [q, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num])
  have hpow : f v ^ q.den = v ^ q.den := by rw [← map_pow, hq, h q.num]
  have hmul : (q.den : ℚ) * (f v).toAdd = (q.den : ℚ) * v.toAdd := by
    simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz) hmul)

/-- Any monoid endomorphism of $\eta^{\mathbb{Z}}$ fixing $\varpi = \eta^n$ (for $n > 0$) is the
identity. -/
theorem monoidHom_int_eq_id_of_fixes_nsmul {n : ℕ} (hn : 0 < n)
    (f : Multiplicative ℤ →* Multiplicative ℤ)
    (h : f (Multiplicative.ofAdd (n : ℤ)) = Multiplicative.ofAdd (n : ℤ)) :
    f = MonoidHom.id _ := by
  have hpow : f (Multiplicative.ofAdd 1) ^ n = Multiplicative.ofAdd (n : ℤ) := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, h]
  have h1 : f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 :=
    Multiplicative.toAdd.injective <| mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))
      (by simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow)
  refine MonoidHom.ext fun v ↦ ?_
  have hv : v = Multiplicative.ofAdd (1 : ℤ) ^ v.toAdd := Multiplicative.toAdd.injective (by simp)
  conv_lhs => rw [hv]
  rw [map_zpow, h1, ← hv]; rfl

/-! ### Galois group of $\mathrm{aRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(K_n)$ (Proposition A.4) -/

/-- The carrier monoid $\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}}$ of
$\mathrm{aRes}_{\mathbb{F}_{1^n}/\mathbb{F}_1}(K_n)$. -/
abbrev KnMonoid (n : ℕ) : Type := Multiplicative (ZMod n) × Multiplicative ℤ

/-- The submonoid $\mathbb{Z}/n\mathbb{Z} \times \varpi^{\mathbb{Z}} \le
\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}}$ where $\varpi = \eta^n$. -/
def Q1nSubmonoid (n : ℕ) : Submonoid (KnMonoid n) where
  carrier := { p | (n : ℤ) ∣ p.2.toAdd }
  one_mem' := dvd_zero _
  mul_mem' := fun ha hb ↦ by simpa using dvd_add ha hb

/-- Membership characterization for `Q1nSubmonoid`. -/
@[simp]
theorem mem_Q1nSubmonoid (n : ℕ) (p : KnMonoid n) :
    p ∈ Q1nSubmonoid n ↔ (n : ℤ) ∣ p.2.toAdd := by rfl

private def sigmaSharpHom (n : ℕ) :
    Multiplicative (ZMod n) →* MulAut (KnMonoid n) where
  toFun a :=
    { toFun := fun p ↦ (p.1 * Multiplicative.ofAdd (a.toAdd * (p.2.toAdd : ZMod n)), p.2)
      invFun := fun p ↦ (p.1 * Multiplicative.ofAdd (-(a.toAdd * (p.2.toAdd : ZMod n))), p.2)
      left_inv := fun _ ↦ Prod.ext (by simp [mul_assoc]) rfl
      right_inv := fun _ ↦ Prod.ext (by simp [mul_assoc]) rfl
      map_mul' := fun _ _ ↦ Prod.ext (by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, mul_add, ofAdd_add]
        exact mul_mul_mul_comm _ _ _ _) rfl }
  map_one' := MulEquiv.ext fun _ ↦ Prod.ext (by simp) rfl
  map_mul' a b := MulEquiv.ext fun p ↦ Prod.ext (Multiplicative.toAdd.injective <| by
    change p.1.toAdd + (a.toAdd + b.toAdd) * (p.2.toAdd : ZMod n) =
      p.1.toAdd + b.toAdd * (p.2.toAdd : ZMod n) + a.toAdd * (p.2.toAdd : ZMod n); ring) rfl

/-- The explicit monoid automorphism $\sigma_n^\sharp : (i, \eta^j) \mapsto (i + j, \eta^j)$ of
$\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}}$. -/
def sigmaSharp (n : ℕ) : MulAut (KnMonoid n) :=
  sigmaSharpHom n (Multiplicative.ofAdd 1)

/-- Evaluation of `sigmaSharp`. -/
@[simp]
theorem sigmaSharp_apply (n : ℕ) (p : KnMonoid n) :
    sigmaSharp n p = (p.1 * Multiplicative.ofAdd (p.2.toAdd : ZMod n), p.2) := by
  change (p.1 * Multiplicative.ofAdd (1 * (p.2.toAdd : ZMod n)), p.2) = _; rw [one_mul]

/-- The automorphism $\sigma_n^\sharp$ fixes $\mathbb{Z}/n\mathbb{Z} \times \varpi^{\mathbb{Z}}$
pointwise. -/
theorem sigmaSharp_fixes_Q1nSubmonoid (n : ℕ) {p : KnMonoid n}
    (hp : p ∈ Q1nSubmonoid n) : sigmaSharp n p = p := by
  rcases hp with ⟨k, hk⟩; exact Prod.ext (by simp [hk]) rfl

/-- The Galois group $\mathrm{Gal}(K_n/\mathbb{Q}_{1^n})$ of monoid automorphisms of
$\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}}$ fixing
$\mathbb{Z}/n\mathbb{Z} \times \varpi^{\mathbb{Z}}$. -/
def GalKnOverQ1n (n : ℕ) : Subgroup (MulAut (KnMonoid n)) where
  carrier := { f | ∀ p ∈ Q1nSubmonoid n, f p = p }
  one_mem' := fun _ _ ↦ rfl
  mul_mem' := by rintro f g hf hg p hp; change f (g p) = p; rw [hg p hp, hf p hp]
  inv_mem' := by rintro f hf p hp; simpa using (congrArg f.symm (hf p hp)).symm

/-- Membership characterization for `GalKnOverQ1n`. -/
@[simp]
theorem mem_GalKnOverQ1n (n : ℕ) (f : MulAut (KnMonoid n)) :
    f ∈ GalKnOverQ1n n ↔ ∀ p ∈ Q1nSubmonoid n, f p = p := by rfl

/-- The automorphism $\sigma_n^\sharp$ lies in `GalKnOverQ1n n`. -/
theorem sigmaSharp_mem_GalKnOverQ1n (n : ℕ) : sigmaSharp n ∈ GalKnOverQ1n n :=
  fun _ hp ↦ sigmaSharp_fixes_Q1nSubmonoid n hp

private theorem galKnOverQ1n_apply (n : ℕ) [NeZero n] {f : MulAut (KnMonoid n)}
    (hf : f ∈ GalKnOverQ1n n) (p : KnMonoid n) :
    f p = (p.1 * Multiplicative.ofAdd
      ((f (1, Multiplicative.ofAdd 1)).1.toAdd * (p.2.toAdd : ZMod n)), p.2) := by
  have h2_gen : (f (1, Multiplicative.ofAdd 1)).2 = Multiplicative.ofAdd 1 := by
    have hpow : f ((1, Multiplicative.ofAdd 1) ^ n) = (1, Multiplicative.ofAdd (n : ℤ)) := by
      convert hf (1, Multiplicative.ofAdd (n : ℤ)) (dvd_refl _) using 2
      exact Prod.ext (by simp) (by simp [← ofAdd_nsmul])
    rw [map_pow] at hpow
    have h2pow : (f (1, Multiplicative.ofAdd 1)).2 ^ n = Multiplicative.ofAdd (n : ℤ) := by
      simpa using congrArg Prod.snd hpow
    exact Multiplicative.toAdd.injective <|
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
        (by simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd h2pow)
  have hp : p = (p.1, 1) * (1, Multiplicative.ofAdd 1) ^ p.2.toAdd :=
    Prod.ext (by simp) (Multiplicative.toAdd.injective (by simp))
  conv_lhs => rw [hp]
  rw [map_mul, map_zpow, hf (p.1, 1) (dvd_zero _)]
  refine Prod.ext ?_ ?_
  · change p.1 * (f (1, Multiplicative.ofAdd 1)).1 ^ p.2.toAdd = _
    congr 1; exact Multiplicative.toAdd.injective (by simp [zsmul_eq_mul, mul_comm])
  · change 1 * (f (1, Multiplicative.ofAdd 1)).2 ^ p.2.toAdd = p.2
    rw [one_mul, h2_gen]; exact Multiplicative.toAdd.injective (by simp)

/-- Canonical isomorphism $\mathrm{Gal}(K_n/\mathbb{Q}_{1^n}) \simeq \mathbb{Z}/n\mathbb{Z}$. -/
def galKnOverQ1n_mulEquiv (n : ℕ) [NeZero n] : GalKnOverQ1n n ≃* Multiplicative (ZMod n) where
  toFun f := (f.1 (1, Multiplicative.ofAdd 1)).1
  invFun a := ⟨sigmaSharpHom n a, fun _ ⟨k, hk⟩ ↦ Prod.ext (by simp [sigmaSharpHom, hk]) rfl⟩
  left_inv f := Subtype.ext <| MulEquiv.ext fun p ↦ (galKnOverQ1n_apply n f.2 p).symm
  right_inv _ := by simp [sigmaSharpHom]
  map_mul' f g := by
    have hg2 : (g.1 (1, Multiplicative.ofAdd 1)).2 = Multiplicative.ofAdd 1 := by
      simpa using congrArg Prod.snd (galKnOverQ1n_apply n g.2 (1, Multiplicative.ofAdd 1))
    change (f.1 (g.1 (1, Multiplicative.ofAdd 1))).1 = _
    rw [galKnOverQ1n_apply n f.2 (g.1 (1, Multiplicative.ofAdd 1))]; simp [hg2, mul_comm]

/-- `galKnOverQ1n_mulEquiv` sends $\sigma_n^\sharp$ to $1 \in \mathbb{Z}/n\mathbb{Z}$. -/
@[simp]
theorem galKnOverQ1n_mulEquiv_sigmaSharp (n : ℕ) [NeZero n] :
    galKnOverQ1n_mulEquiv n ⟨sigmaSharp n, sigmaSharp_mem_GalKnOverQ1n n⟩ =
      Multiplicative.ofAdd 1 := by simp [galKnOverQ1n_mulEquiv]

/-- The Galois group `GalKnOverQ1n n` is cyclic, generated by $\sigma_n^\sharp$. -/
theorem galKnOverQ1n_eq_zpowers (n : ℕ) [NeZero n] :
    GalKnOverQ1n n = Subgroup.zpowers (sigmaSharp n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (sigmaSharp_mem_GalKnOverQ1n n))
  intro f hf; refine ⟨((f (1, Multiplicative.ofAdd 1)).1.toAdd.val : ℤ), MulEquiv.ext fun p ↦ ?_⟩
  change (sigmaSharp n ^ ((f (1, Multiplicative.ofAdd 1)).1.toAdd.val : ℤ)) p = f p
  have hpow : Multiplicative.ofAdd (1 : ZMod n) ^ (f (1, Multiplicative.ofAdd 1)).1.toAdd.val =
      (f (1, Multiplicative.ofAdd 1)).1 := Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  rw [zpow_natCast, sigmaSharp, ← map_pow, hpow, galKnOverQ1n_apply n hf p]; rfl

/-- The Galois group `GalKnOverQ1n n` has order $n$. -/
theorem card_galKnOverQ1n (n : ℕ) [NeZero n] : Nat.card (GalKnOverQ1n n) = n := by
  rw [Nat.card_congr (galKnOverQ1n_mulEquiv n).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-! ### Joint Galois group $\mathrm{Gal}(K_n/\mathbb{Q}_1)$ and inverse limits -/

/-- Frobenius permutation on $\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}}$, acting by
$(i, x) \mapsto (i + 1, x)$. -/
def frobPermKn (n : ℕ) : Equiv.Perm (KnMonoid n) where
  toFun p := (p.1 * Multiplicative.ofAdd 1, p.2)
  invFun p := (p.1 * Multiplicative.ofAdd (-1), p.2)
  left_inv _ := Prod.ext (by simp [mul_assoc]) rfl
  right_inv _ := Prod.ext (by simp [mul_assoc]) rfl

/-- Evaluation of `frobPermKn`. -/
@[simp]
theorem frobPermKn_apply (n : ℕ) (p : KnMonoid n) :
    frobPermKn n p = (p.1 * Multiplicative.ofAdd 1, p.2) := by rfl

/-- The Frobenius permutation commutes with $\sigma_n^\sharp$. -/
theorem commute_frobPermKn_sigmaSharp (n : ℕ) :
    Commute (frobPermKn n) (sigmaSharp n).toEquiv :=
  Equiv.ext fun _ ↦ Prod.ext (by simp [Equiv.Perm.mul_apply, mul_right_comm]) rfl

/-- The joint Galois group $\mathrm{Gal}(K_n/\mathbb{Q}_1) = \langle \varphi, \sigma_n^\sharp
\rangle$ inside $\mathrm{Sym}(\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}})$. -/
def GalKnOverQ1 (n : ℕ) : Subgroup (Equiv.Perm (KnMonoid n)) :=
  Subgroup.closure {frobPermKn n, (sigmaSharp n).toEquiv}

/-- The Frobenius permutation belongs to `GalKnOverQ1 n`. -/
theorem frobPermKn_mem_GalKnOverQ1 (n : ℕ) : frobPermKn n ∈ GalKnOverQ1 n :=
  Subgroup.subset_closure (by simp)

/-- The permutation underlying $\sigma_n^\sharp$ belongs to `GalKnOverQ1 n`. -/
theorem sigmaSharp_mem_GalKnOverQ1 (n : ℕ) :
    (sigmaSharp n).toEquiv ∈ GalKnOverQ1 n := Subgroup.subset_closure (by simp)

private def knActionHom (n : ℕ) :
    Multiplicative (ZMod n) × Multiplicative (ZMod n) →* Equiv.Perm (KnMonoid n) where
  toFun ab :=
    { toFun := fun p ↦
        (p.1 * ab.1 * Multiplicative.ofAdd (ab.2.toAdd * (p.2.toAdd : ZMod n)), p.2)
      invFun := fun p ↦
        (p.1 * ab.1⁻¹ * Multiplicative.ofAdd (-(ab.2.toAdd * (p.2.toAdd : ZMod n))), p.2)
      left_inv := fun _ ↦ Prod.ext (Multiplicative.toAdd.injective (by simp; abel)) rfl
      right_inv := fun _ ↦ Prod.ext (Multiplicative.toAdd.injective (by simp; abel)) rfl }
  map_one' := Equiv.ext fun _ ↦ Prod.ext (by simp) rfl
  map_mul' ab₁ ab₂ := Equiv.ext fun p ↦ Prod.ext (Multiplicative.toAdd.injective <| by
    change p.1.toAdd + (ab₁.1.toAdd + ab₂.1.toAdd) +
        (ab₁.2.toAdd + ab₂.2.toAdd) * (p.2.toAdd : ZMod n) =
      p.1.toAdd + ab₂.1.toAdd + ab₂.2.toAdd * (p.2.toAdd : ZMod n) + ab₁.1.toAdd +
        ab₁.2.toAdd * (p.2.toAdd : ZMod n); ring) rfl

private theorem knActionHom_mem (n : ℕ) [NeZero n]
    (ab : Multiplicative (ZMod n) × Multiplicative (ZMod n)) :
    knActionHom n ab ∈ GalKnOverQ1 n := by
  have hab : ab = (Multiplicative.ofAdd (1 : ZMod n), (1 : Multiplicative (ZMod n))) ^
      ab.1.toAdd.val * ((1 : Multiplicative (ZMod n)), Multiplicative.ofAdd (1 : ZMod n)) ^
      ab.2.toAdd.val := Prod.ext (Multiplicative.toAdd.injective (by simp [nsmul_eq_mul]))
        (Multiplicative.toAdd.injective (by simp [nsmul_eq_mul]))
  rw [hab, map_mul, map_pow, map_pow,
    show knActionHom n (Multiplicative.ofAdd 1, 1) = frobPermKn n from
      Equiv.ext fun _ ↦ Prod.ext (by simp [knActionHom]) rfl,
    show knActionHom n (1, Multiplicative.ofAdd 1) = (sigmaSharp n).toEquiv from
      Equiv.ext fun _ ↦ Prod.ext (by simp [knActionHom]) rfl]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (frobPermKn_mem_GalKnOverQ1 n) _)
    (Subgroup.pow_mem _ (sigmaSharp_mem_GalKnOverQ1 n) _)

private theorem galKnOverQ1_mem_range (n : ℕ) {g : Equiv.Perm (KnMonoid n)}
    (hg : g ∈ GalKnOverQ1 n) : ∃ ab, knActionHom n ab = g := by
  have hle : GalKnOverQ1 n ≤ (knActionHom n).range := by
    rw [GalKnOverQ1, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨(Multiplicative.ofAdd 1, 1), Equiv.ext fun _ ↦ Prod.ext (by simp [knActionHom]) rfl⟩
    · exact ⟨(1, Multiplicative.ofAdd 1), Equiv.ext fun _ ↦ Prod.ext (by simp [knActionHom]) rfl⟩
  exact hle hg

/-- Canonical isomorphism $\mathrm{Gal}(K_n/\mathbb{Q}_1) \simeq (\mathbb{Z}/n\mathbb{Z})^2$
sending $\varphi \mapsto (1, 0)$ and $\sigma_n^\sharp \mapsto (0, 1)$. -/
def galKnOverQ1_mulEquiv (n : ℕ) [NeZero n] :
    GalKnOverQ1 n ≃* Multiplicative (ZMod n) × Multiplicative (ZMod n) where
  toFun f := ((f.1 (1, 1)).1, (f.1 (1, 1)).1⁻¹ * (f.1 (1, Multiplicative.ofAdd 1)).1)
  invFun ab := ⟨knActionHom n ab, knActionHom_mem n ab⟩
  left_inv f := by
    obtain ⟨ab, hab⟩ := galKnOverQ1_mem_range n f.2
    refine Subtype.ext ?_; change knActionHom n ((f.1 (1, 1)).1, _) = f.1
    rw [← hab]; congr 1; exact Prod.ext (by simp [knActionHom]) (by simp [knActionHom])
  right_inv _ := Prod.ext (by simp [knActionHom]) (by simp [knActionHom])
  map_mul' f g := by
    obtain ⟨ab₁, hab₁⟩ := galKnOverQ1_mem_range n f.2
    obtain ⟨ab₂, hab₂⟩ := galKnOverQ1_mem_range n g.2
    have hfg : (f * g).1 = knActionHom n (ab₁ * ab₂) := by rw [map_mul, hab₁, hab₂]; rfl
    change (((f * g).1 (1, 1)).1, _) = _; rw [hfg, ← hab₁, ← hab₂]
    exact Prod.ext (by simp [knActionHom])
      (Multiplicative.toAdd.injective (by simp [knActionHom]; abel))

/-- `galKnOverQ1_mulEquiv` sends the Frobenius shift to $(1, 0) \in
(\mathbb{Z}/n\mathbb{Z})^2$. -/
@[simp]
theorem galKnOverQ1_mulEquiv_frob (n : ℕ) [NeZero n] :
    galKnOverQ1_mulEquiv n ⟨frobPermKn n, frobPermKn_mem_GalKnOverQ1 n⟩ =
      (Multiplicative.ofAdd 1, 1) := by simp [galKnOverQ1_mulEquiv]

/-- `galKnOverQ1_mulEquiv` sends $\sigma_n^\sharp$ to $(0, 1) \in (\mathbb{Z}/n\mathbb{Z})^2$. -/
theorem galKnOverQ1_mulEquiv_sigmaSharp (n : ℕ) [NeZero n] :
    galKnOverQ1_mulEquiv n ⟨(sigmaSharp n).toEquiv, sigmaSharp_mem_GalKnOverQ1 n⟩ =
      (1, Multiplicative.ofAdd 1) := by simp [galKnOverQ1_mulEquiv]

/-- The joint Galois group `GalKnOverQ1 n` has order $n^2$. -/
theorem card_galKnOverQ1 (n : ℕ) [NeZero n] : Nat.card (GalKnOverQ1 n) = n ^ 2 := by
  rw [Nat.card_congr (galKnOverQ1_mulEquiv n).toEquiv, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, sq]

private def zmodCastMulHom {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    Multiplicative (ZMod n) →* Multiplicative (ZMod m) where
  toFun x := Multiplicative.ofAdd (ZMod.castHom h (ZMod m) x.toAdd)
  map_one' := by simp
  map_mul' _ _ := by rw [toAdd_mul, map_add, ofAdd_add]

private theorem zmodCastMulHom_ofAdd_one {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    zmodCastMulHom h (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
  simp only [zmodCastMulHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_one]

private theorem zmodCastMulHom_refl {n : ℕ+} (h : (n : ℕ) ∣ n) :
    zmodCastMulHom h = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ by
    simp [zmodCastMulHom, show ZMod.castHom h (ZMod n) = RingHom.id _ from Subsingleton.elim _ _]

private theorem zmodCastMulHom_comp_apply {k m n : ℕ+} (h₁ : (k : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ n)
    (x : Multiplicative (ZMod n)) :
    zmodCastMulHom h₁ (zmodCastMulHom h₂ x) = zmodCastMulHom (dvd_trans h₁ h₂) x := by
  simp only [zmodCastMulHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  exact congrArg Multiplicative.ofAdd (RingHom.congr_fun (ZMod.castHom_comp h₁ h₂) x.toAdd)

private theorem zmod_div_mul_castHom_val {m n : ℕ+} (h : (m : ℕ) ∣ n) (x : ZMod n) :
    (((n : ℕ) / m : ℕ) : ZMod n) * ((ZMod.castHom h (ZMod m) x).val : ZMod n) =
      (((n : ℕ) / m : ℕ) : ZMod n) * x := by
  let d : ℕ := (n : ℕ) / m
  have hdm : d * (m : ℕ) = n := by rw [mul_comm, Nat.mul_div_cancel' h]
  have hcast : ZMod.castHom h (ZMod m) x = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hval : (ZMod.castHom h (ZMod m) x).val = x.val % m := by
    rw [hcast, ZMod.val_natCast]
  have hnat : (n : ℕ) * (x.val / m) + d * (x.val % m) = d * x.val := by
    calc (n : ℕ) * (x.val / m) + d * (x.val % m)
      _ = d * ((m : ℕ) * (x.val / m) + x.val % m) := by rw [mul_add, ← mul_assoc, hdm]
      _ = d * x.val := by rw [Nat.div_add_mod]
  have hzmod := congrArg (Nat.cast : ℕ → ZMod n) hnat
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
    ZMod.natCast_zmod_val] at hzmod
  rw [hval]; exact hzmod

/-- Genuine monoid embedding $\mathbb{Z}/m\mathbb{Z} \times \eta_m^{\mathbb{Z}} \hookrightarrow
\mathbb{Z}/n\mathbb{Z} \times \eta_n^{\mathbb{Z}}$ for $m \mid n$, sending
$(i, \eta_m^j) \mapsto ((n/m)i, \eta_n^{(n/m)j})$. -/
def knMonoidEmbed {m n : ℕ+} (h : (m : ℕ) ∣ n) : KnMonoid (m : ℕ) →* KnMonoid (n : ℕ) where
  toFun p :=
    (Multiplicative.ofAdd ((((n : ℕ) / m : ℕ) : ZMod n) * (p.1.toAdd.val : ZMod n)),
      Multiplicative.ofAdd ((((n : ℕ) / m : ℕ) : ℤ) * p.2.toAdd))
  map_one' := Prod.ext (by simp) (by simp)
  map_mul' p q := by
    refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
    · have hpq : p.1.toAdd + q.1.toAdd =
          ZMod.castHom h (ZMod m) ((p.1.toAdd.val + q.1.toAdd.val : ℕ) : ZMod n) := by
        rw [map_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      change (((n : ℕ) / m : ℕ) : ZMod n) * ((p.1.toAdd + q.1.toAdd).val : ZMod n) =
        (((n : ℕ) / m : ℕ) : ZMod n) * (p.1.toAdd.val : ZMod n) +
          (((n : ℕ) / m : ℕ) : ZMod n) * (q.1.toAdd.val : ZMod n)
      rw [hpq, zmod_div_mul_castHom_val h, Nat.cast_add, mul_add]
    · change (((n : ℕ) / m : ℕ) : ℤ) * (p.2.toAdd + q.2.toAdd) =
        (((n : ℕ) / m : ℕ) : ℤ) * p.2.toAdd + (((n : ℕ) / m : ℕ) : ℤ) * q.2.toAdd
      ring

/-- Evaluation of `knMonoidEmbed`. -/
@[simp]
theorem knMonoidEmbed_apply {m n : ℕ+} (h : (m : ℕ) ∣ n) (p : KnMonoid (m : ℕ)) :
    knMonoidEmbed h p =
      (Multiplicative.ofAdd ((((n : ℕ) / m : ℕ) : ZMod n) * (p.1.toAdd.val : ZMod n)),
        Multiplicative.ofAdd ((((n : ℕ) / m : ℕ) : ℤ) * p.2.toAdd)) := by rfl

private def knMonoidRetract (m n : ℕ+) (q : KnMonoid (n : ℕ)) : KnMonoid (m : ℕ) :=
  (Multiplicative.ofAdd (((q.1.toAdd.val / ((n : ℕ) / m) : ℕ) : ZMod m)),
    Multiplicative.ofAdd (q.2.toAdd / (((n : ℕ) / m : ℕ) : ℤ)))

private theorem knMonoidRetract_knMonoidEmbed {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (p : KnMonoid (m : ℕ)) : knMonoidRetract m n (knMonoidEmbed h p) = p := by
  let d : ℕ := (n : ℕ) / m
  have hdm : d * (m : ℕ) = n := by rw [mul_comm, Nat.mul_div_cancel' h]
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ n.ne_zero (by rw [← hdm, h0, zero_mul])
  have hlt : d * p.1.toAdd.val < n := hdm ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hd0
  refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
  · simp only [knMonoidRetract, knMonoidEmbed_apply, toAdd_ofAdd]
    rw [show ((d : ZMod n) * (p.1.toAdd.val : ZMod n)).val = d * p.1.toAdd.val from by
      rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt],
      Nat.mul_div_right _ hd0, ZMod.natCast_zmod_val]
  · simp only [knMonoidRetract, knMonoidEmbed_apply, toAdd_ofAdd]
    exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd0.ne')

/-- The monoid embedding `knMonoidEmbed h` is injective for $m \mid n$. -/
theorem knMonoidEmbed_injective {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    Function.Injective (knMonoidEmbed h) :=
  Function.LeftInverse.injective (knMonoidRetract_knMonoidEmbed h)

/-- `knMonoidEmbed h` pulls back the base submonoid `Q1nSubmonoid n` to `Q1nSubmonoid m`. -/
theorem knMonoidEmbed_mem_Q1nSubmonoid_iff {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (p : KnMonoid (m : ℕ)) :
    knMonoidEmbed h p ∈ Q1nSubmonoid (n : ℕ) ↔ p ∈ Q1nSubmonoid (m : ℕ) := by
  let d : ℕ := (n : ℕ) / m
  have hdm : d * (m : ℕ) = n := by rw [mul_comm, Nat.mul_div_cancel' h]
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr fun h0 ↦
    n.ne_zero (by rw [← hdm, h0, zero_mul])
  simp only [mem_Q1nSubmonoid, knMonoidEmbed_apply, toAdd_ofAdd]
  rw [show ((n : ℕ) : ℤ) = (d : ℤ) * (m : ℤ) by exact_mod_cast hdm.symm]
  exact mul_dvd_mul_iff_left hd0

private theorem knMonoidEmbed_apply_galKnOverQ1n {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) (p : KnMonoid (m : ℕ)) :
    knMonoidEmbed h (p.1 * Multiplicative.ofAdd
      (ZMod.castHom h (ZMod m) (f.1 (1, Multiplicative.ofAdd 1)).1.toAdd * (p.2.toAdd : ZMod m)),
      p.2) = f.1 (knMonoidEmbed h p) := by
  let a : ZMod n := (f.1 (1, Multiplicative.ofAdd 1)).1.toAdd
  let am : ZMod m := ZMod.castHom h (ZMod m) a
  have hmul : (p.1 * Multiplicative.ofAdd (am * (p.2.toAdd : ZMod m)), p.2) =
      p * (Multiplicative.ofAdd (am * (p.2.toAdd : ZMod m)), 1) :=
    Prod.ext rfl (mul_one p.2).symm
  change knMonoidEmbed h (p.1 * Multiplicative.ofAdd (am * (p.2.toAdd : ZMod m)), p.2) = _
  rw [hmul, map_mul, galKnOverQ1n_apply (n : ℕ) f.2 (knMonoidEmbed h p)]
  refine Prod.ext (Multiplicative.toAdd.injective ?_) (by simp)
  simp only [Prod.fst_mul, knMonoidEmbed_apply, toAdd_mul, toAdd_ofAdd]
  congr 1
  have hcast :
      ZMod.castHom h (ZMod m) (a * (p.2.toAdd : ZMod n)) = am * (p.2.toAdd : ZMod m) := by
    rw [map_mul, map_intCast]
  rw [← hcast, zmod_div_mul_castHom_val h, Int.cast_mul, Int.cast_natCast]
  ring

/-- Every automorphism in `GalKnOverQ1n n` preserves the embedded submonoid
`Set.range (knMonoidEmbed h)`. -/
theorem galKnOverQ1n_range_embed_invariant {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) (p : KnMonoid (m : ℕ)) :
    f.1 (knMonoidEmbed h p) ∈ Set.range (knMonoidEmbed h) :=
  ⟨_, knMonoidEmbed_apply_galKnOverQ1n h f p⟩

private theorem knMonoidEmbed_retract_apply {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) (p : KnMonoid (m : ℕ)) :
    knMonoidEmbed h (knMonoidRetract m n (f.1 (knMonoidEmbed h p))) =
      f.1 (knMonoidEmbed h p) := by
  obtain ⟨q, hq⟩ := galKnOverQ1n_range_embed_invariant h f p
  rw [← hq, knMonoidRetract_knMonoidEmbed]

/-- Transition homomorphism $\mathrm{Gal}(K_n/\mathbb{Q}_{1^n}) \to
\mathrm{Gal}(K_m/\mathbb{Q}_{1^m})$ for $m \mid n$, defined directly by geometric restriction
along `knMonoidEmbed h`. -/
def galKnOverQ1nRes {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    GalKnOverQ1n (n : ℕ) →* GalKnOverQ1n (m : ℕ) where
  toFun f :=
    ⟨{ toFun := fun p ↦ knMonoidRetract m n (f.1 (knMonoidEmbed h p))
       invFun := fun p ↦ knMonoidRetract m n ((f⁻¹).1 (knMonoidEmbed h p))
       left_inv := fun p ↦ knMonoidEmbed_injective h <| by
         rw [knMonoidEmbed_retract_apply h f⁻¹, knMonoidEmbed_retract_apply h f]
         change ((f⁻¹ * f).1) (knMonoidEmbed h p) = knMonoidEmbed h p
         simp
       right_inv := fun p ↦ knMonoidEmbed_injective h <| by
         rw [knMonoidEmbed_retract_apply h f, knMonoidEmbed_retract_apply h f⁻¹]
         change ((f * f⁻¹).1) (knMonoidEmbed h p) = knMonoidEmbed h p
         simp
       map_mul' := fun p q ↦ knMonoidEmbed_injective h <| by
         rw [knMonoidEmbed_retract_apply h f (p * q), map_mul, map_mul, map_mul,
           knMonoidEmbed_retract_apply h f p, knMonoidEmbed_retract_apply h f q] },
     fun p hp ↦ by
       change knMonoidRetract m n (f.1 (knMonoidEmbed h p)) = p
       rw [f.2 _ ((knMonoidEmbed_mem_Q1nSubmonoid_iff h p).mpr hp),
         knMonoidRetract_knMonoidEmbed]⟩
  map_one' := Subtype.ext <| MulEquiv.ext fun p ↦ knMonoidRetract_knMonoidEmbed h p
  map_mul' f g := Subtype.ext <| MulEquiv.ext fun p ↦ knMonoidEmbed_injective h <| by
    change knMonoidEmbed h (knMonoidRetract m n ((f * g).1 (knMonoidEmbed h p))) =
      knMonoidEmbed h (knMonoidRetract m n (f.1 (knMonoidEmbed h
        (knMonoidRetract m n (g.1 (knMonoidEmbed h p))))))
    rw [knMonoidEmbed_retract_apply h (f * g), knMonoidEmbed_retract_apply h f,
      knMonoidEmbed_retract_apply h g]; rfl

/-- Geometric restriction specification: `galKnOverQ1nRes h f` restricts `f` along
`knMonoidEmbed h`. -/
theorem galKnOverQ1nRes_spec {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) (p : KnMonoid (m : ℕ)) :
    f.1 (knMonoidEmbed h p) = knMonoidEmbed h ((galKnOverQ1nRes h f).1 p) :=
  (knMonoidEmbed_retract_apply h f p).symm

/-- Uniqueness of the restricted automorphism in `GalKnOverQ1n m` along `knMonoidEmbed h`. -/
theorem galKnOverQ1nRes_unique {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) (g : GalKnOverQ1n (m : ℕ))
    (hg : ∀ p, f.1 (knMonoidEmbed h p) = knMonoidEmbed h (g.1 p)) :
    g = galKnOverQ1nRes h f :=
  Subtype.ext <| MulEquiv.ext fun p ↦ knMonoidEmbed_injective h <|
    (hg p).symm.trans (galKnOverQ1nRes_spec h f p)

private theorem galKnOverQ1n_mulEquiv_res {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) :
    galKnOverQ1n_mulEquiv (m : ℕ) (galKnOverQ1nRes h f) =
      zmodCastMulHom h (galKnOverQ1n_mulEquiv (n : ℕ) f) := by
  have heq := knMonoidEmbed_injective h <|
    (galKnOverQ1nRes_spec h f (1, Multiplicative.ofAdd 1)).symm.trans
      (knMonoidEmbed_apply_galKnOverQ1n h f (1, Multiplicative.ofAdd 1)).symm
  simpa [galKnOverQ1n_mulEquiv, zmodCastMulHom] using congrArg Prod.fst heq

/-- `galKnOverQ1nRes` sends $\sigma_n^\sharp$ to $\sigma_m^\sharp$. -/
@[simp]
theorem galKnOverQ1nRes_sigmaSharp {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    galKnOverQ1nRes h ⟨sigmaSharp (n : ℕ), sigmaSharp_mem_GalKnOverQ1n (n : ℕ)⟩ =
      ⟨sigmaSharp (m : ℕ), sigmaSharp_mem_GalKnOverQ1n (m : ℕ)⟩ :=
  (galKnOverQ1n_mulEquiv (m : ℕ)).injective <| by
    simp [galKnOverQ1n_mulEquiv_res, zmodCastMulHom_ofAdd_one]

/-- Identity functoriality of `galKnOverQ1nRes`. -/
@[simp]
theorem galKnOverQ1nRes_refl {n : ℕ+} (h : (n : ℕ) ∣ n) :
    galKnOverQ1nRes h = MonoidHom.id (GalKnOverQ1n (n : ℕ)) :=
  MonoidHom.ext fun f ↦ (galKnOverQ1n_mulEquiv (n : ℕ)).injective <| by
    simp [galKnOverQ1n_mulEquiv_res, zmodCastMulHom_refl]

/-- Composition functoriality of `galKnOverQ1nRes`. -/
theorem galKnOverQ1nRes_comp {k m n : ℕ+} (h₁ : (k : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ n) :
    (galKnOverQ1nRes h₁).comp (galKnOverQ1nRes h₂) = galKnOverQ1nRes (dvd_trans h₁ h₂) :=
  MonoidHom.ext fun f ↦ (galKnOverQ1n_mulEquiv (k : ℕ)).injective <| by
    simp [galKnOverQ1n_mulEquiv_res, zmodCastMulHom_comp_apply]

/-- Canonical unramified projection $\mathbb{Z}/n\mathbb{Z} \times \eta^{\mathbb{Z}} \to
\mathbb{Z}/m\mathbb{Z}$ for $m \mid n$. -/
def knProjFst {m n : ℕ+} (h : (m : ℕ) ∣ n) : KnMonoid (n : ℕ) → Multiplicative (ZMod m) :=
  fun p ↦ Multiplicative.ofAdd (ZMod.castHom h (ZMod m) p.1.toAdd)

/-- Evaluation of `knProjFst`. -/
@[simp]
theorem knProjFst_apply {m n : ℕ+} (h : (m : ℕ) ∣ n) (p : KnMonoid (n : ℕ)) :
    knProjFst h p = Multiplicative.ofAdd (ZMod.castHom h (ZMod m) p.1.toAdd) := by rfl

/-- Canonical inclusion of the tame inertia subgroup
$\mathrm{Gal}(K_n/\mathbb{Q}_{1^n}) \hookrightarrow \mathrm{Gal}(K_n/\mathbb{Q}_1)$. -/
def galKnOverQ1nToQ1 (n : ℕ) [NeZero n] : GalKnOverQ1n n →* GalKnOverQ1 n where
  toFun f := ⟨f.1.toEquiv, by
    have hf : f.1.toEquiv = knActionHom n (1, galKnOverQ1n_mulEquiv n f) :=
      Equiv.ext fun p ↦
        (galKnOverQ1n_apply n f.2 p).trans (by simp [knActionHom, galKnOverQ1n_mulEquiv])
    rw [hf]; exact knActionHom_mem n _⟩
  map_one' := Subtype.ext <| Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl

/-- Underlying permutation of `galKnOverQ1nToQ1 n f`. -/
@[simp]
theorem galKnOverQ1nToQ1_coe (n : ℕ) [NeZero n] (f : GalKnOverQ1n n) :
    (galKnOverQ1nToQ1 n f).1 = f.1.toEquiv := by rfl

/-- Transition homomorphism $\mathrm{Gal}(K_n/\mathbb{Q}_1) \to \mathrm{Gal}(K_m/\mathbb{Q}_1)$
for $m \mid n$. -/
def galKnOverQ1Res {m n : ℕ+} (h : (m : ℕ) ∣ n) : GalKnOverQ1 (n : ℕ) →* GalKnOverQ1 (m : ℕ) :=
  ((galKnOverQ1_mulEquiv (m : ℕ)).symm.toMonoidHom.comp
    ((zmodCastMulHom h).prodMap (zmodCastMulHom h))).comp
    (galKnOverQ1_mulEquiv (n : ℕ)).toMonoidHom

/-- `galKnOverQ1Res` sends the Frobenius shift at level $n$ to that at level $m$. -/
@[simp]
theorem galKnOverQ1Res_frob {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    galKnOverQ1Res h ⟨frobPermKn (n : ℕ), frobPermKn_mem_GalKnOverQ1 (n : ℕ)⟩ =
      ⟨frobPermKn (m : ℕ), frobPermKn_mem_GalKnOverQ1 (m : ℕ)⟩ :=
  (galKnOverQ1_mulEquiv (m : ℕ)).injective <| by simp [galKnOverQ1Res, zmodCastMulHom_ofAdd_one]

/-- `galKnOverQ1Res` sends $\sigma_n^\sharp$ to $\sigma_m^\sharp$. -/
theorem galKnOverQ1Res_sigmaSharp {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    galKnOverQ1Res h ⟨(sigmaSharp (n : ℕ)).toEquiv, sigmaSharp_mem_GalKnOverQ1 (n : ℕ)⟩ =
      ⟨(sigmaSharp (m : ℕ)).toEquiv, sigmaSharp_mem_GalKnOverQ1 (m : ℕ)⟩ :=
  (galKnOverQ1_mulEquiv (m : ℕ)).injective <| by
    simp only [galKnOverQ1Res, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, galKnOverQ1_mulEquiv_sigmaSharp, MonoidHom.coe_prodMap,
      Prod.map_apply, zmodCastMulHom_ofAdd_one, map_one]

private theorem frobPermKn_pow_apply (d k : ℕ) (q : KnMonoid d) :
    (frobPermKn d ^ k) q = (q.1 * Multiplicative.ofAdd (k : ZMod d), q.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    exact Prod.ext (Multiplicative.toAdd.injective (by simp; abel)) rfl

/-- On powers of Frobenius, `galKnOverQ1Res h` intertwines the unramified projection
`knProjFst h`. -/
theorem galKnOverQ1Res_frob_compat {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (a : Multiplicative (ZMod n)) (p : KnMonoid (n : ℕ)) :
    knProjFst h ((frobPermKn (n : ℕ) ^ a.toAdd.val) p) =
      ((galKnOverQ1Res h ⟨frobPermKn (n : ℕ) ^ a.toAdd.val,
        Subgroup.pow_mem _ (frobPermKn_mem_GalKnOverQ1 (n : ℕ)) a.toAdd.val⟩).1
        (knProjFst h p, 1)).1 := by
  have hpow : (⟨frobPermKn (n : ℕ) ^ a.toAdd.val,
      Subgroup.pow_mem _ (frobPermKn_mem_GalKnOverQ1 (n : ℕ)) a.toAdd.val⟩ :
      GalKnOverQ1 (n : ℕ)) =
      ⟨frobPermKn (n : ℕ), frobPermKn_mem_GalKnOverQ1 (n : ℕ)⟩ ^ a.toAdd.val := rfl
  rw [hpow, map_pow, galKnOverQ1Res_frob, Subgroup.coe_pow, frobPermKn_pow_apply,
    frobPermKn_pow_apply]
  dsimp only [knProjFst]; rw [toAdd_mul, toAdd_ofAdd, map_add, map_natCast, ofAdd_add]

/-- On the tame inertia subgroup `GalKnOverQ1n`, `galKnOverQ1Res h` coincides with the geometric
restriction `galKnOverQ1nRes h` along `knMonoidEmbed h`. -/
theorem galKnOverQ1Res_inertia_compat {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (f : GalKnOverQ1n (n : ℕ)) :
    galKnOverQ1Res h (galKnOverQ1nToQ1 (n : ℕ) f) =
      galKnOverQ1nToQ1 (m : ℕ) (galKnOverQ1nRes h f) := by
  have heq : ∀ (d : ℕ) [NeZero d] (g : GalKnOverQ1n d),
      galKnOverQ1_mulEquiv d (galKnOverQ1nToQ1 d g) = (1, galKnOverQ1n_mulEquiv d g) :=
    fun d _ g ↦ by
      have hg1 : g.1 (1, 1) = (1, 1) := map_one g.1
      simp [galKnOverQ1_mulEquiv, galKnOverQ1n_mulEquiv, hg1]
  refine (galKnOverQ1_mulEquiv (m : ℕ)).injective ?_
  simp [galKnOverQ1Res, heq, galKnOverQ1n_mulEquiv_res]

/-- Identity functoriality of `galKnOverQ1Res`. -/
@[simp]
theorem galKnOverQ1Res_refl {n : ℕ+} (h : (n : ℕ) ∣ n) :
    galKnOverQ1Res h = MonoidHom.id (GalKnOverQ1 (n : ℕ)) :=
  MonoidHom.ext fun f ↦ (galKnOverQ1_mulEquiv (n : ℕ)).injective <| by
    simp [galKnOverQ1Res, zmodCastMulHom_refl]

/-- Composition functoriality of `galKnOverQ1Res`. -/
theorem galKnOverQ1Res_comp {k m n : ℕ+} (h₁ : (k : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ n) :
    (galKnOverQ1Res h₁).comp (galKnOverQ1Res h₂) = galKnOverQ1Res (dvd_trans h₁ h₂) :=
  MonoidHom.ext fun f ↦ (galKnOverQ1_mulEquiv (k : ℕ)).injective <| Prod.ext
    (by simp [galKnOverQ1Res, zmodCastMulHom_comp_apply])
    (by simp [galKnOverQ1Res, zmodCastMulHom_comp_apply])

private def invLimitSubgroup {G : ℕ+ → Type} [∀ n, Group (G n)]
    (res : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → G n →* G m) : Subgroup (∀ n : ℕ+, G n) where
  carrier := { f | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), res h (f n) = f m }
  one_mem' := fun _ _ _ ↦ map_one _
  mul_mem' := fun hf hg m n h ↦ by simp [map_mul, hf m n h, hg m n h]
  inv_mem' := fun hf m n h ↦ by simp [map_inv, hf m n h]

/-- Inverse limit $\varprojlim_{n} \mathrm{Gal}(K_n/\mathbb{Q}_{1^n})$ over $n \in
\mathbb{N}_{>0}$ ordered by divisibility. -/
def InvLimitGalTrOverUr : Subgroup (∀ n : ℕ+, GalKnOverQ1n (n : ℕ)) :=
  invLimitSubgroup (fun h ↦ galKnOverQ1nRes h)

/-- Membership characterization for `InvLimitGalTrOverUr`. -/
@[simp]
theorem mem_InvLimitGalTrOverUr (f : ∀ n : ℕ+, GalKnOverQ1n (n : ℕ)) :
    f ∈ InvLimitGalTrOverUr ↔
      ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), galKnOverQ1nRes h (f n) = f m := by rfl

/-- Inverse limit $\varprojlim_{n} \mathrm{Gal}(K_n/\mathbb{Q}_1)$ over $n \in \mathbb{N}_{>0}$
ordered by divisibility. -/
def InvLimitGalTr : Subgroup (∀ n : ℕ+, GalKnOverQ1 (n : ℕ)) :=
  invLimitSubgroup (fun h ↦ galKnOverQ1Res h)

/-- Membership characterization for `InvLimitGalTr`. -/
@[simp]
theorem mem_InvLimitGalTr (f : ∀ n : ℕ+, GalKnOverQ1 (n : ℕ)) :
    f ∈ InvLimitGalTr ↔
      ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), galKnOverQ1Res h (f n) = f m := by rfl

/-- Canonical isomorphism $\varprojlim_n \mathrm{Gal}(K_n/\mathbb{Q}_{1^n}) \simeq
\hat{\mathbb{Z}}$. -/
noncomputable def invLimitGalTrOverUr_mulEquiv_zHat :
    InvLimitGalTrOverUr ≃* TauCeti.zHat.{0} := by
  let φ : TauCeti.zHat.{0} →* InvLimitGalTrOverUr :=
    { toFun := fun z ↦
        ⟨fun n ↦ (galKnOverQ1n_mulEquiv (n : ℕ)).symm
            (Multiplicative.ofAdd (TauCeti.zHat.toZMod n (Additive.ofMul z))),
          fun m n h ↦ (galKnOverQ1n_mulEquiv (m : ℕ)).injective <| by
            simp only [galKnOverQ1n_mulEquiv_res, MulEquiv.apply_symm_apply, zmodCastMulHom,
              MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
            exact congrArg Multiplicative.ofAdd <|
              congrArg (fun g : Additive TauCeti.zHat.{0} →+* ZMod m ↦ g (Additive.ofMul z))
                (TauCeti.zHat.castHom_comp_toZMod h)⟩
      map_one' := Subtype.ext <| funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp [ofMul_mul, map_add, ofAdd_add] }
  refine (MulEquiv.ofBijective φ ⟨fun _ _ h ↦ Additive.ofMul.injective <|
    TauCeti.zHat.ext_of_toZMod fun n ↦ by
      simpa [φ] using congrArg (fun f : InvLimitGalTrOverUr ↦
        (galKnOverQ1n_mulEquiv (n : ℕ) (f.1 n)).toAdd) h, fun f ↦ ?_⟩).symm
  let x : ∀ n : ℕ+, ZMod n := fun n ↦ (galKnOverQ1n_mulEquiv (n : ℕ) (f.1 n)).toAdd
  have hx : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (x n) = x m := fun m n h ↦ by
    simpa [x, galKnOverQ1n_mulEquiv_res, zmodCastMulHom] using
      congrArg (fun g ↦ (galKnOverQ1n_mulEquiv (m : ℕ) g).toAdd) (f.2 m n h)
  obtain ⟨a, ha, _⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq x hx
  exact ⟨Additive.toMul a, Subtype.ext <| funext fun n ↦ by simp [φ, ha n, x]⟩

private def invLimitGalTr_mulEquiv_prod :
    InvLimitGalTr ≃* InvLimitGalTrOverUr × InvLimitGalTrOverUr where
  toFun f :=
    (⟨fun n ↦ (galKnOverQ1n_mulEquiv (n : ℕ)).symm (galKnOverQ1_mulEquiv (n : ℕ) (f.1 n)).1,
        fun m n h ↦ (galKnOverQ1n_mulEquiv (m : ℕ)).injective <| by
          simpa [galKnOverQ1n_mulEquiv_res, galKnOverQ1Res] using
            congrArg (fun g ↦ (galKnOverQ1_mulEquiv (m : ℕ) g).1) (f.2 m n h)⟩,
      ⟨fun n ↦ (galKnOverQ1n_mulEquiv (n : ℕ)).symm (galKnOverQ1_mulEquiv (n : ℕ) (f.1 n)).2,
        fun m n h ↦ (galKnOverQ1n_mulEquiv (m : ℕ)).injective <| by
          simpa [galKnOverQ1n_mulEquiv_res, galKnOverQ1Res] using
            congrArg (fun g ↦ (galKnOverQ1_mulEquiv (m : ℕ) g).2) (f.2 m n h)⟩)
  invFun fg :=
    ⟨fun n ↦ (galKnOverQ1_mulEquiv (n : ℕ)).symm
        (galKnOverQ1n_mulEquiv (n : ℕ) (fg.1.1 n), galKnOverQ1n_mulEquiv (n : ℕ) (fg.2.1 n)),
      fun m n h ↦ (galKnOverQ1_mulEquiv (m : ℕ)).injective <| by
        have h1 := congrArg (galKnOverQ1n_mulEquiv (m : ℕ)) (fg.1.2 m n h)
        have h2 := congrArg (galKnOverQ1n_mulEquiv (m : ℕ)) (fg.2.2 m n h)
        rw [galKnOverQ1n_mulEquiv_res] at h1 h2
        simpa [galKnOverQ1Res] using congrArg₂ Prod.mk h1 h2⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ :=
    Prod.ext (Subtype.ext <| funext fun _ ↦ by simp) (Subtype.ext <| funext fun _ ↦ by simp)
  map_mul' _ _ := Prod.ext
    (Subtype.ext <| funext fun _ ↦ by simp [Subgroup.coe_mul, Pi.mul_apply])
    (Subtype.ext <| funext fun _ ↦ by simp [Subgroup.coe_mul, Pi.mul_apply])

/-- Canonical isomorphism $\varprojlim_n \mathrm{Gal}(K_n/\mathbb{Q}_1) \simeq
\hat{\mathbb{Z}} \times \hat{\mathbb{Z}}$. -/
noncomputable def invLimitGalTr_mulEquiv_zHatProd :
    InvLimitGalTr ≃* TauCeti.zHat.{0} × TauCeti.zHat.{0} :=
  invLimitGalTr_mulEquiv_prod.trans
    (invLimitGalTrOverUr_mulEquiv_zHat.prodCongr invLimitGalTrOverUr_mulEquiv_zHat)

/-- Any family of monoid endomorphisms of $\varpi^{\mathbb{Q}}$ indexed by an arbitrary type
$\iota$ that fixes $\varpi^{\mathbb{Z}}$ (`Q1Submonoid`) pointwise in every coordinate is
identically the identity family. -/
theorem q1Tr_algebraEndo_eq_id :
    ∀ (ι : Type*) (f : ι → (Multiplicative ℚ →* Multiplicative ℚ)),
      (∀ i x, x ∈ Q1Submonoid → f i x = x) → ∀ i, f i = MonoidHom.id _ :=
  fun _ f h i ↦ monoidHom_rat_eq_id_of_fixes_int (f i) fun k ↦
    h i _ ((mem_Q1Submonoid _).mpr ⟨k, rfl⟩)

/-- Unconditional non-degenerate witness for the tame and joint Galois groups at $n = 3$. -/
theorem q1TameGalois_nonvacuity :
    Nat.card (GalKnOverQ1n 3) = 3 ∧ Nat.card (GalKnOverQ1 3) = 9 :=
  ⟨card_galKnOverQ1n 3, by simpa using card_galKnOverQ1 3⟩

end Papers.arxiv_2204_00658
