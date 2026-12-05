module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2202_07452.CodingSpaces

/-!
# Algebraic Reductions and Divisibility Machinery for Section 2 (`arXiv:2202.07452`)

This module formalizes the algebraic constructions and isomorphism equivalences underlying the
three Shelah–Ulrich reductions in Section 2 (, `main.tex:253-280`) of Laskowski and
Ulrich (`arXiv:2202.07452v1`):

- **Free-cover construction (Theorem 22 of `[ShU]`, `main.tex:275`)**: `freeCoverHom`,
  `freeCoverTaggedGroup`, and `nonempty_iso_freeCoverTaggedGroup_iff`.
- **Pure-subgroup resolution (Lemma 17 of `[ShU]`, `main.tex:276`)**: `pureCoverTaggedGroup`,
  `isPureSubgroup_pureCoverTaggedGroup`, and `nonempty_iso_pureCoverTaggedGroup_iff`.
- **Divisibility and prime-localization machinery (Lemma 19 of `[ShU]`, `main.tex:277-278`)**:
  Bézout membership `coprime_nsmul_mem`, the integer lattice `intLatticeSubgroup` inside
  $\mathbb{N} \to_0 \mathbb{Q}$, $p^\infty$-divisibility vanishing
  `eq_zero_of_forall_pow_nsmul_coprime`, the localized subgroups `zInvPSubgroup`, and the
  pairwise distinct prime family `primeP0`, `primeP1`, `primeP2`, `primeQ`, `primeR`.
-/

public section

namespace Papers.arxiv_2202_07452

open FirstOrder FirstOrder.Language Function MeasureTheory Set TopologicalSpace

/-! ### 1. Free-cover construction on $\bigoplus_\omega \mathbb{Z}$ (Theorem 22 of `[ShU]`) -/

/-- Canonical surjective homomorphism $\pi_e : (\mathbb{N} \to_0 \mathbb{Z}) \to+ M$ sending the
$i$-th standard basis element $e_i$ to $e^{-1}(i) \in M$. -/
noncomputable def freeCoverHom (M : Type*) [AddCommGroup M] (e : M ≃ ℕ) : (ℕ →₀ ℤ) →+ M :=
  Finsupp.liftAddHom fun i : ℕ ↦ zmultiplesHom M (e.symm i)

@[simp]
theorem freeCoverHom_single {M : Type*} [AddCommGroup M] (e : M ≃ ℕ) (i : ℕ) (k : ℤ) :
    freeCoverHom M e (Finsupp.single i k) = k • e.symm i := by
  simp [freeCoverHom]

theorem freeCoverHom_single_one {M : Type*} [AddCommGroup M] (e : M ≃ ℕ) (m : M) :
    freeCoverHom M e (Finsupp.single (e m) 1) = m := by
  simp [freeCoverHom]

/-- Free-cover tagged abelian group on $\bigoplus_\omega \mathbb{Z} = (\mathbb{N} \to_0 \mathbb{Z})$
associated to a countable tagged abelian group $(M, (U_n)_n)$ and enumeration $e : M \simeq
\mathbb{N}$ (Theorem 22 of `[ShU]`, `main.tex:275`): subgroup $0$ is $\ker(\pi_e)$ and subgroup
$n + 1$ is $\pi_e^{-1}(U_n)$. -/
noncomputable def freeCoverTaggedGroup {M : Type*} [AddCommGroup M] (T : TaggedAbelianGroup M)
    (e : M ≃ ℕ) : TaggedAbelianGroup (ℕ →₀ ℤ) where
  subgroups
    | 0 => (freeCoverHom M e).ker
    | n + 1 => (T.subgroups n).comap (freeCoverHom M e)

@[simp]
theorem mem_freeCoverTaggedGroup_zero_iff {M : Type*} [AddCommGroup M] (T : TaggedAbelianGroup M)
    (e : M ≃ ℕ) (v : ℕ →₀ ℤ) :
    v ∈ (freeCoverTaggedGroup T e).subgroups 0 ↔ freeCoverHom M e v = 0 := Iff.rfl

@[simp]
theorem mem_freeCoverTaggedGroup_succ_iff {M : Type*} [AddCommGroup M] (T : TaggedAbelianGroup M)
    (e : M ≃ ℕ) (n : ℕ) (v : ℕ →₀ ℤ) :
    v ∈ (freeCoverTaggedGroup T e).subgroups (n + 1) ↔
      freeCoverHom M e v ∈ T.subgroups n := Iff.rfl

/-- Two countable tagged abelian groups are isomorphic iff their free covers on
$\bigoplus_\omega \mathbb{Z}$ are isomorphic (Theorem 22 of `[ShU]`, `main.tex:275`). -/
theorem nonempty_iso_freeCoverTaggedGroup_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (T₁ : TaggedAbelianGroup M) (e₁ : M ≃ ℕ) (T₂ : TaggedAbelianGroup N) (e₂ : N ≃ ℕ) :
    Nonempty ((freeCoverTaggedGroup T₁ e₁).Iso (freeCoverTaggedGroup T₂ e₂)) ↔
      Nonempty (T₁.Iso T₂) := by
  constructor
  · rintro ⟨Φ⟩
    let s₁ : M → (ℕ →₀ ℤ) := fun m ↦ Finsupp.single (e₁ m) 1
    let s₂ : N → (ℕ →₀ ℤ) := fun y ↦ Finsupp.single (e₂ y) 1
    let toFun : M → N := fun m ↦ freeCoverHom N e₂ (Φ (s₁ m))
    let invFun : N → M := fun y ↦ freeCoverHom M e₁ (Φ.symm (s₂ y))
    have hfactor₁ (v : ℕ →₀ ℤ) : toFun (freeCoverHom M e₁ v) = freeCoverHom N e₂ (Φ v) := by
      have hker : v - s₁ (freeCoverHom M e₁ v) ∈ (freeCoverTaggedGroup T₁ e₁).subgroups 0 := by
        simp [s₁]
      have hker₂ : Φ (v - s₁ (freeCoverHom M e₁ v)) ∈
          (freeCoverTaggedGroup T₂ e₂).subgroups 0 :=
        (Φ.map_mem_iff 0 _).2 hker
      rw [mem_freeCoverTaggedGroup_zero_iff, Φ.map_sub, map_sub, sub_eq_zero] at hker₂
      exact hker₂.symm
    have hfactor₂ (w : ℕ →₀ ℤ) :
        invFun (freeCoverHom N e₂ w) = freeCoverHom M e₁ (Φ.symm w) := by
      have hker : w - s₂ (freeCoverHom N e₂ w) ∈ (freeCoverTaggedGroup T₂ e₂).subgroups 0 := by
        simp [s₂]
      have hker₁ : Φ.symm (w - s₂ (freeCoverHom N e₂ w)) ∈
          (freeCoverTaggedGroup T₁ e₁).subgroups 0 :=
        (Φ.symm.map_mem_iff 0 _).2 hker
      rw [mem_freeCoverTaggedGroup_zero_iff, Φ.symm.map_sub, map_sub, sub_eq_zero] at hker₁
      exact hker₁.symm
    refine ⟨{
      toAddEquiv := {
        toFun := toFun
        invFun := invFun
        left_inv := fun m ↦ by
          dsimp [toFun]
          rw [hfactor₂, Φ.symm_apply_apply]
          simp [s₁]
        right_inv := fun y ↦ by
          dsimp [invFun]
          rw [hfactor₁, Φ.apply_symm_apply]
          simp [s₂]
        map_add' := fun m₁ m₂ ↦ by
          have h1 : m₁ + m₂ = freeCoverHom M e₁ (s₁ m₁ + s₁ m₂) := by simp [s₁]
          conv_lhs => rw [h1, hfactor₁]
          simp [toFun] }
      map_mem_iff' := fun n m ↦ by
        change freeCoverHom N e₂ (Φ (s₁ m)) ∈ T₂.subgroups n ↔ m ∈ T₁.subgroups n
        rw [← mem_freeCoverTaggedGroup_succ_iff, Φ.map_mem_iff (n + 1),
          mem_freeCoverTaggedGroup_succ_iff]
        simp [s₁] }⟩
  · rintro ⟨f⟩
    let σ : Equiv.Perm ℕ := (e₁.symm.trans f.toAddEquiv.toEquiv).trans e₂
    let Φ : (ℕ →₀ ℤ) ≃+ (ℕ →₀ ℤ) := Finsupp.domCongr σ
    have hcomp : (freeCoverHom N e₂).comp Φ.toAddMonoidHom =
        f.toAddEquiv.toAddMonoidHom.comp (freeCoverHom M e₁) := by
      ext i
      simp [Φ, σ]
    have hcomp_apply (v : ℕ →₀ ℤ) : freeCoverHom N e₂ (Φ v) = f (freeCoverHom M e₁ v) :=
      DFunLike.congr_fun hcomp v
    refine ⟨{
      toAddEquiv := Φ
      map_mem_iff' := fun m v ↦ by
        cases m with
        | zero =>
          simp only [mem_freeCoverTaggedGroup_zero_iff, hcomp_apply]
          exact ⟨fun h ↦ f.toAddEquiv.injective (h.trans f.map_zero.symm),
            fun h ↦ by rw [h, f.map_zero]⟩
        | succ n =>
          simp only [mem_freeCoverTaggedGroup_succ_iff, hcomp_apply, f.map_mem_iff] }⟩

/-! ### 2. Pure-subgroup resolution on $\bigoplus_\omega \mathbb{Z}$ (Lemma 17 of `[ShU]`) -/

/-- Transport of a `TaggedAbelianGroup` along an additive equivalence $e : A \simeq_+ B$. -/
def TaggedAbelianGroup.map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (T : TaggedAbelianGroup A) (e : A ≃+ B) : TaggedAbelianGroup B where
  subgroups n := (T.subgroups n).comap e.symm.toAddMonoidHom

@[simp]
theorem TaggedAbelianGroup.mem_map_subgroups_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (T : TaggedAbelianGroup A) (e : A ≃+ B) (n : ℕ) (b : B) :
    b ∈ (T.map e).subgroups n ↔ e.symm b ∈ T.subgroups n := Iff.rfl

/-- Canonical isomorphism between `T` and `T.map e` induced by $e : A \simeq_+ B$. -/
def TaggedAbelianGroup.isoMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (T : TaggedAbelianGroup A) (e : A ≃+ B) : T.Iso (T.map e) where
  toAddEquiv := e
  map_mem_iff' n a := by simp

theorem isPureSubgroup_map_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (T : TaggedAbelianGroup A) (e : A ≃+ B) (n : ℕ) :
    IsPureSubgroup ((T.map e).subgroups n) ↔ IsPureSubgroup (T.subgroups n) := by
  simp only [isPureSubgroup_iff, TaggedAbelianGroup.mem_map_subgroups_iff]
  refine ⟨fun h k a hk hka ↦ ?_, fun h k b hk hkb ↦ ?_⟩
  · obtain ⟨u, hu, hku⟩ := h k (e a) hk (by simpa [map_nsmul] using hka)
    refine ⟨e.symm u, hu, e.injective ?_⟩
    simpa [map_nsmul] using hku
  · obtain ⟨u, hu, hku⟩ := h k (e.symm b) hk (by simpa [map_nsmul] using hkb)
    refine ⟨e u, by simpa using hu, e.symm.injective ?_⟩
    simpa [map_nsmul] using hku

private theorem isPureSubgroup_ker_finsupp_int {A ι : Type*} [AddCommGroup A]
    (ψ : A →+ (ι →₀ ℤ)) : IsPureSubgroup ψ.ker := by
  rw [isPureSubgroup_iff]
  intro k a hk hka
  refine ⟨a, ?_, rfl⟩
  rw [AddMonoidHom.mem_ker, map_nsmul] at hka
  rw [AddMonoidHom.mem_ker]
  ext i
  have hi : (k : ℤ) * (ψ a i) = 0 := by simpa [nsmul_eq_mul] using DFunLike.congr_fun hka i
  exact (mul_eq_zero.1 hi).resolve_left (Nat.cast_ne_zero.2 hk)

/-- Homomorphism $\phi_{T, n} : ((\mathbb{N} \times (\mathbb{N} \to_0 \mathbb{Z})) \to_0 \mathbb{Z})
\to+ (\mathbb{N} \to_0 \mathbb{Z})$ sending basis element $e_{(n, v)}$ ($v \in U_n$) to $v$ and all
other basis elements to $0$ (Lemma 17 of `[ShU]`, `main.tex:276`). -/
noncomputable def pureGraphHom (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ) :
    ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ) →+ (ℕ →₀ ℤ) := by
  classical
  exact Finsupp.liftAddHom fun p : ℕ × (ℕ →₀ ℤ) ↦
    if p.1 = n ∧ p.2 ∈ T.subgroups n then zmultiplesHom (ℕ →₀ ℤ) p.2 else 0

theorem pureGraphHom_single_of_mem (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ)
    {v : ℕ →₀ ℤ} (hv : v ∈ T.subgroups n) (k : ℤ) :
    pureGraphHom T n (Finsupp.single (n, v) k) = k • v := by
  classical
  simp [pureGraphHom, hv]

theorem pureGraphHom_single_of_not (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ)
    (p : ℕ × (ℕ →₀ ℤ)) (hp : ¬(p.1 = n ∧ p.2 ∈ T.subgroups n)) (k : ℤ) :
    pureGraphHom T n (Finsupp.single p k) = 0 := by
  classical
  simp [pureGraphHom, hp]

theorem pureGraphHom_mem (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ)
    (g : (ℕ × (ℕ →₀ ℤ)) →₀ ℤ) :
    pureGraphHom T n g ∈ T.subgroups n := by
  induction g using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact (T.subgroups n).zero_mem
  | single_add p k w _ _ ih =>
    rw [map_add]
    refine (T.subgroups n).add_mem ?_ ih
    by_cases hp : p.1 = n ∧ p.2 ∈ T.subgroups n
    · rcases p with ⟨m, v⟩
      rcases hp with ⟨rfl, hv⟩
      rw [pureGraphHom_single_of_mem T m hv k]
      exact (T.subgroups m).zsmul_mem hv k
    · rw [pureGraphHom_single_of_not T n p hp k]
      exact (T.subgroups n).zero_mem

theorem exists_pureGraphHom_eq_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ) (f : ℕ →₀ ℤ) :
    (∃ g : (ℕ × (ℕ →₀ ℤ)) →₀ ℤ, pureGraphHom T n g = f) ↔ f ∈ T.subgroups n := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ pureGraphHom_mem T n g, fun hf ↦ ?_⟩
  refine ⟨Finsupp.single (n, f) 1, ?_⟩
  rw [pureGraphHom_single_of_mem T n hf 1, one_zsmul]

/-- Pure-subgroup tagged abelian group on
$(\mathbb{N} \to_0 \mathbb{Z}) \times ((\mathbb{N} \times (\mathbb{N} \to_0 \mathbb{Z})) \to_0
\mathbb{Z})$ associated to $T$ (Lemma 17 of `[ShU]`, `main.tex:276`):
- subgroup $0$ is $P_0 = F \times \{0\}$,
- subgroup $1$ is $Q_0 = \{0\} \times G$,
- subgroup $n + 2$ is $\Gamma_n(T) = \{(\phi_{T, n}(g), g) : g \in G\}$. -/
noncomputable def pureCoverOnProd (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    TaggedAbelianGroup ((ℕ →₀ ℤ) × ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)) where
  subgroups
    | 0 => (AddMonoidHom.snd (ℕ →₀ ℤ) ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)).ker
    | 1 => (AddMonoidHom.fst (ℕ →₀ ℤ) ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)).ker
    | n + 2 =>
      (AddMonoidHom.fst (ℕ →₀ ℤ) ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ) -
        (pureGraphHom T n).comp (AddMonoidHom.snd (ℕ →₀ ℤ) ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ))).ker

@[simp]
theorem mem_pureCoverOnProd_zero_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ))
    (p : (ℕ →₀ ℤ) × ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)) :
    p ∈ (pureCoverOnProd T).subgroups 0 ↔ p.2 = 0 := Iff.rfl

@[simp]
theorem mem_pureCoverOnProd_one_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ))
    (p : (ℕ →₀ ℤ) × ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)) :
    p ∈ (pureCoverOnProd T).subgroups 1 ↔ p.1 = 0 := Iff.rfl

@[simp]
theorem mem_pureCoverOnProd_add_two_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ)
    (p : (ℕ →₀ ℤ) × ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)) :
    p ∈ (pureCoverOnProd T).subgroups (n + 2) ↔ p.1 = pureGraphHom T n p.2 := by
  change p.1 - pureGraphHom T n p.2 = 0 ↔ p.1 = pureGraphHom T n p.2
  exact sub_eq_zero

theorem isPureSubgroup_pureCoverOnProd (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (m : ℕ) :
    IsPureSubgroup ((pureCoverOnProd T).subgroups m) := by
  cases m with
  | zero => exact isPureSubgroup_ker_finsupp_int _
  | succ m =>
    cases m with
    | zero => exact isPureSubgroup_ker_finsupp_int _
    | succ n => exact isPureSubgroup_ker_finsupp_int _

/-- Key recovery identity in Lemma 17 of `[ShU]`: $(f, 0) \in \Gamma_n(T) + Q_0 \iff f \in U_n$. -/
theorem exists_mem_pureCoverOnProd_add_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ)
    (f : ℕ →₀ ℤ) :
    (∃ u v : (ℕ →₀ ℤ) × ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ),
      u ∈ (pureCoverOnProd T).subgroups (n + 2) ∧
      v ∈ (pureCoverOnProd T).subgroups 1 ∧ u + v = (f, 0)) ↔
      f ∈ T.subgroups n := by
  rw [← exists_pureGraphHom_eq_iff]
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    rw [mem_pureCoverOnProd_add_two_iff] at hu
    rw [mem_pureCoverOnProd_one_iff] at hv
    have hfst : u.1 + v.1 = f := congrArg Prod.fst huv
    exact ⟨u.2, by rw [← hu, ← hfst, hv, add_zero]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(pureGraphHom T n g, g), (0, -g), by simp, by simp, by ext <;> simp⟩

theorem nonempty_iso_pureCoverOnProd_iff (T₁ T₂ : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    Nonempty ((pureCoverOnProd T₁).Iso (pureCoverOnProd T₂)) ↔ Nonempty (T₁.Iso T₂) := by
  constructor
  · rintro ⟨Φ⟩
    have hP0 (f : ℕ →₀ ℤ) : (Φ (f, 0)).2 = 0 :=
      (mem_pureCoverOnProd_zero_iff T₂ (Φ (f, 0))).1 ((Φ.map_mem_iff 0 (f, 0)).2 rfl)
    have hP0_symm (f : ℕ →₀ ℤ) : (Φ.symm (f, 0)).2 = 0 :=
      (mem_pureCoverOnProd_zero_iff T₁ (Φ.symm (f, 0))).1 ((Φ.symm.map_mem_iff 0 (f, 0)).2 rfl)
    have hΦ_eq (f : ℕ →₀ ℤ) : Φ (f, 0) = ((Φ (f, 0)).1, 0) :=
      Prod.ext rfl (hP0 f)
    have hΦ_symm_eq (f : ℕ →₀ ℤ) : Φ.symm (f, 0) = ((Φ.symm (f, 0)).1, 0) :=
      Prod.ext rfl (hP0_symm f)
    refine ⟨{
      toAddEquiv := {
        toFun := fun f ↦ (Φ (f, 0)).1
        invFun := fun f ↦ (Φ.symm (f, 0)).1
        left_inv := fun f ↦ by
          have h := congrArg Prod.fst (Φ.symm_apply_apply (f, 0))
          rwa [hΦ_eq] at h
        right_inv := fun f ↦ by
          have h := congrArg Prod.fst (Φ.apply_symm_apply (f, 0))
          rwa [hΦ_symm_eq] at h
        map_add' := fun f₁ f₂ ↦ by
          have h := congrArg Prod.fst (Φ.map_add (f₁, 0) (f₂, 0))
          simpa using h }
      map_mem_iff' := fun n f ↦ by
        change (Φ (f, 0)).1 ∈ T₂.subgroups n ↔ f ∈ T₁.subgroups n
        rw [← exists_mem_pureCoverOnProd_add_iff T₂ n, ← exists_mem_pureCoverOnProd_add_iff T₁ n,
          ← hΦ_eq]
        constructor
        · rintro ⟨u, v, hu, hv, huv⟩
          refine ⟨Φ.symm u, Φ.symm v, (Φ.symm.map_mem_iff (n + 2) u).2 hu,
            (Φ.symm.map_mem_iff 1 v).2 hv, ?_⟩
          rw [← Φ.symm.map_add, huv, Φ.symm_apply_apply]
        · rintro ⟨u, v, hu, hv, huv⟩
          refine ⟨Φ u, Φ v, (Φ.map_mem_iff (n + 2) u).2 hu,
            (Φ.map_mem_iff 1 v).2 hv, ?_⟩
          rw [← Φ.map_add, huv] }⟩
  · rintro ⟨α⟩
    let eBasis : ℕ × (ℕ →₀ ℤ) ≃ ℕ × (ℕ →₀ ℤ) :=
      (Equiv.refl ℕ).prodCongr α.toAddEquiv.toEquiv
    let β : ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ) ≃+ ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ) := Finsupp.domCongr eBasis
    have hcomm (n : ℕ) (g : (ℕ × (ℕ →₀ ℤ)) →₀ ℤ) :
        pureGraphHom T₂ n (β g) = α (pureGraphHom T₁ n g) := by
      have hhom : (pureGraphHom T₂ n).comp β.toAddMonoidHom =
          α.toAddEquiv.toAddMonoidHom.comp (pureGraphHom T₁ n) := by
        refine Finsupp.addHom_ext' fun ⟨m, v⟩ ↦ AddMonoidHom.ext_int ?_
        have hβ : β (Finsupp.single (m, v) 1) = Finsupp.single (m, α v) 1 := by
          simp [β, eBasis]
        simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
          Finsupp.singleAddHom_apply, hβ, TaggedAbelianGroup.Iso.coe_toAddEquiv]
        by_cases hmv : m = n ∧ v ∈ T₁.subgroups n
        · rcases hmv with ⟨rfl, hv⟩
          have hαv : α v ∈ T₂.subgroups m := (α.map_mem_iff m v).2 hv
          rw [pureGraphHom_single_of_mem T₂ m hαv 1, pureGraphHom_single_of_mem T₁ m hv 1]
          simp
        · have hαmv : ¬((m, α v).1 = n ∧ (m, α v).2 ∈ T₂.subgroups n) := by
            rwa [α.map_mem_iff]
          rw [pureGraphHom_single_of_not T₂ n (m, α v) hαmv 1,
            pureGraphHom_single_of_not T₁ n (m, v) hmv 1, α.map_zero]
      exact DFunLike.congr_fun hhom g
    refine ⟨{
      toAddEquiv := α.toAddEquiv.prodCongr β
      map_mem_iff' := fun m p ↦ by
        rcases p with ⟨f, g⟩
        cases m with
        | zero =>
          rw [mem_pureCoverOnProd_zero_iff, mem_pureCoverOnProd_zero_iff]
          change β g = 0 ↔ g = 0
          exact ⟨fun h ↦ β.injective (h.trans β.map_zero.symm),
            fun h ↦ by rw [h, β.map_zero]⟩
        | succ m =>
          cases m with
          | zero =>
            rw [mem_pureCoverOnProd_one_iff, mem_pureCoverOnProd_one_iff]
            change α f = 0 ↔ f = 0
            exact ⟨fun h ↦ (EquivLike.injective α) (h.trans α.map_zero.symm),
              fun h ↦ by rw [h, α.map_zero]⟩
          | succ n =>
            rw [mem_pureCoverOnProd_add_two_iff, mem_pureCoverOnProd_add_two_iff]
            change α f = pureGraphHom T₂ n (β g) ↔ f = pureGraphHom T₁ n g
            rw [hcomm, (EquivLike.injective α).eq_iff] }⟩

/-- Canonical additive equivalence
$((\mathbb{N} \to_0 \mathbb{Z}) \times ((\mathbb{N} \times (\mathbb{N} \to_0 \mathbb{Z})) \to_0
\mathbb{Z})) \simeq_+ (\mathbb{N} \to_0 \mathbb{Z})$. -/
noncomputable def pureCarrierAddEquiv :
    ((ℕ →₀ ℤ) × ((ℕ × (ℕ →₀ ℤ)) →₀ ℤ)) ≃+ (ℕ →₀ ℤ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm.trans
    (Finsupp.domCongr
      (Classical.choice
        (nonempty_equiv_of_countable (α := ℕ ⊕ (ℕ × (ℕ →₀ ℤ))) (β := ℕ))))

/-- Pure-subgroup resolution of a tagged abelian group $T$ on $\bigoplus_\omega \mathbb{Z}$
(Lemma 17 of `[ShU]`, `main.tex:276`). -/
noncomputable def pureCoverTaggedGroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    TaggedAbelianGroup (ℕ →₀ ℤ) :=
  (pureCoverOnProd T).map pureCarrierAddEquiv

@[simp]
theorem mem_pureCoverTaggedGroup_subgroups_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ))
    (m : ℕ) (v : ℕ →₀ ℤ) :
    v ∈ (pureCoverTaggedGroup T).subgroups m ↔
      pureCarrierAddEquiv.symm v ∈ (pureCoverOnProd T).subgroups m := Iff.rfl

theorem isPureSubgroup_pureCoverTaggedGroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (m : ℕ) :
    IsPureSubgroup ((pureCoverTaggedGroup T).subgroups m) :=
  (isPureSubgroup_map_iff (pureCoverOnProd T) pureCarrierAddEquiv m).2
    (isPureSubgroup_pureCoverOnProd T m)

theorem nonempty_iso_pureCoverTaggedGroup_iff (T₁ T₂ : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    Nonempty ((pureCoverTaggedGroup T₁).Iso (pureCoverTaggedGroup T₂)) ↔
      Nonempty (T₁.Iso T₂) := by
  rw [← nonempty_iso_pureCoverOnProd_iff T₁ T₂]
  dsimp [pureCoverTaggedGroup]
  refine ⟨fun ⟨Φ⟩ ↦ ⟨((pureCoverOnProd T₁).isoMap pureCarrierAddEquiv).trans
      (Φ.trans ((pureCoverOnProd T₂).isoMap pureCarrierAddEquiv).symm)⟩,
    fun ⟨Ψ⟩ ↦ ⟨((pureCoverOnProd T₁).isoMap pureCarrierAddEquiv).symm.trans
      (Ψ.trans ((pureCoverOnProd T₂).isoMap pureCarrierAddEquiv))⟩⟩

/-! ### 3. Divisibility, Bézout membership, and pairwise distinct primes (Lemma 19 of `[ShU]`) -/

/-- **Bézout subgroup membership**: if $\gcd(A, B) = 1$, $A \cdot v \in S$, and $B \cdot v \in S$,
then $v \in S$. -/
theorem coprime_nsmul_mem {V : Type*} [AddCommGroup V] (S : AddSubgroup V) {A B : ℕ}
    (hcop : Nat.Coprime A B) {v : V} (hA : A • v ∈ S) (hB : B • v ∈ S) : v ∈ S := by
  have hgcd : (Nat.gcd A B : ℤ) = (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B :=
    Nat.gcd_eq_gcd_ab A B
  rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  have hv : v = Nat.gcdA A B • (A • v) + Nat.gcdB A B • (B • v) := by
    calc v = (1 : ℤ) • v := (one_zsmul v).symm
      _ = ((A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B) • v := by rw [← hgcd]
      _ = (Nat.gcdA A B * (A : ℤ)) • v + (Nat.gcdB A B * (B : ℤ)) • v := by
        rw [add_zsmul, mul_comm (A : ℤ), mul_comm (B : ℤ)]
      _ = Nat.gcdA A B • (A • v) + Nat.gcdB A B • (B • v) := by
        rw [mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
  rw [hv]
  exact S.add_mem (S.zsmul_mem hA _) (S.zsmul_mem hB _)

/-- Canonical embedding
$\iota : (\mathbb{N} \to_0 \mathbb{Z}) \to+ (\mathbb{N} \to_0 \mathbb{Q})$. -/
noncomputable def intToRatFinsupp : (ℕ →₀ ℤ) →+ (ℕ →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

@[simp]
theorem intToRatFinsupp_apply (u : ℕ →₀ ℤ) (i : ℕ) :
    intToRatFinsupp u i = (u i : ℚ) := by
  simp [intToRatFinsupp]

@[simp]
theorem intToRatFinsupp_single (i : ℕ) (k : ℤ) :
    intToRatFinsupp (Finsupp.single i k) = Finsupp.single i (k : ℚ) := by
  simp [intToRatFinsupp]

theorem intToRatFinsupp_injective : Function.Injective intToRatFinsupp := by
  intro u v h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [intToRatFinsupp_apply] at hi
  exact Int.cast_injective hi

/-- The integer lattice $F_0 = \iota(\mathbb{N} \to_0 \mathbb{Z}) \le (\mathbb{N} \to_0
\mathbb{Q})$. -/
noncomputable def intLatticeSubgroup : AddSubgroup (ℕ →₀ ℚ) :=
  intToRatFinsupp.range

@[simp]
theorem mem_intLatticeSubgroup_iff {v : ℕ →₀ ℚ} :
    v ∈ intLatticeSubgroup ↔ ∃ u : ℕ →₀ ℤ, intToRatFinsupp u = v := Iff.rfl

theorem intToRatFinsupp_mem_intLatticeSubgroup (u : ℕ →₀ ℤ) :
    intToRatFinsupp u ∈ intLatticeSubgroup :=
  ⟨u, rfl⟩

/-- Every element of $\mathbb{N} \to_0 \mathbb{Q}$ can be cleared into `intLatticeSubgroup` by a
nonzero natural multiple. -/
theorem exists_nsmul_mem_intLatticeSubgroup (v : ℕ →₀ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ N • v ∈ intLatticeSubgroup := by
  induction v using Finsupp.induction with
  | zero => exact ⟨1, one_ne_zero, by simp [intLatticeSubgroup.zero_mem]⟩
  | single_add i q w _ _ ih =>
    obtain ⟨N, hN, hNw⟩ := ih
    refine ⟨q.den * N, mul_ne_zero q.den_nz hN, ?_⟩
    rw [nsmul_add, mul_comm q.den N, mul_nsmul', mul_comm N q.den, mul_nsmul']
    refine intLatticeSubgroup.add_mem (intLatticeSubgroup.nsmul_mem ?_ N)
      (intLatticeSubgroup.nsmul_mem hNw q.den)
    refine ⟨Finsupp.single i q.num, ?_⟩
    rw [intToRatFinsupp_single, Finsupp.smul_single, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]

private theorem finsupp_rat_nsmul_eq_zero_iff {N : ℕ} (hN : N ≠ 0) {v : ℕ →₀ ℚ} :
    N • v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  ext i
  have hi : (N : ℚ) * v i = 0 := by simpa [nsmul_eq_mul] using DFunLike.congr_fun h i
  exact (mul_eq_zero.1 hi).resolve_left (Nat.cast_ne_zero.2 hN)

/-- If $q > 1$ and $v \in \mathbb{N} \to_0 \mathbb{Q}$ is $q^m$-divisible up to factors coprime to
$q$ for every $m \in \mathbb{N}$, then $v = 0$. -/
theorem eq_zero_of_forall_pow_nsmul_coprime {q : ℕ} (hq : 1 < q) {v : ℕ →₀ ℚ}
    (h : ∀ m : ℕ, ∃ (w : ℕ →₀ ℚ) (B : ℕ),
      Nat.Coprime B q ∧ (q ^ m : ℕ) • w = v ∧ B • w ∈ intLatticeSubgroup) :
    v = 0 := by
  obtain ⟨N, hN, u, hu⟩ := exists_nsmul_mem_intLatticeSubgroup v
  rw [← finsupp_rat_nsmul_eq_zero_iff hN, ← hu]
  suffices hu0 : u = 0 by rw [hu0, map_zero]
  ext i
  let m : ℕ := (u i).natAbs + 1
  obtain ⟨w, B, hcop, hw, hBw⟩ := h m
  have hz_mem : N • w ∈ intLatticeSubgroup := by
    refine coprime_nsmul_mem intLatticeSubgroup (hcop.pow_right m) ?_ ?_
    · rw [nsmul_left_comm]
      exact intLatticeSubgroup.nsmul_mem hBw N
    · rw [nsmul_left_comm, hw, ← hu]
      exact intToRatFinsupp_mem_intLatticeSubgroup u
  obtain ⟨z, hz⟩ := hz_mem
  have hu_eq : (q ^ m : ℕ) • z = u := by
    apply intToRatFinsupp_injective
    rw [map_nsmul, hz, nsmul_left_comm, hw, hu]
  have hi : q ^ m * (z i).natAbs = (u i).natAbs := by
    have hi' := congrArg Int.natAbs (DFunLike.congr_fun hu_eq i)
    simpa [Int.natAbs_mul] using hi'
  have hlt : (u i).natAbs < q ^ m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt (Nat.lt_pow_self hq))
  rw [← hi] at hlt
  have hzi : (z i).natAbs = 0 := by
    by_contra hne
    exact not_le_of_gt hlt (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne))
  have hzi0 : z i = 0 := Int.natAbs_eq_zero.1 hzi
  have hui := DFunLike.congr_fun hu_eq i
  simpa [hzi0] using hui.symm

/-- The localized subgroup $\mathbb{Z}[1/p] U = \{v \in \mathbb{N} \to_0 \mathbb{Q} : \exists k \in
\mathbb{N},\; \exists u \in U,\; p^k \cdot v = \iota(u)\}$. -/
noncomputable def zInvPSubgroup (p : ℕ) (U : AddSubgroup (ℕ →₀ ℤ)) : AddSubgroup (ℕ →₀ ℚ) where
  carrier := {v : ℕ →₀ ℚ | ∃ (k : ℕ) (u : ℕ →₀ ℤ), u ∈ U ∧ (p ^ k : ℕ) • v = intToRatFinsupp u}
  zero_mem' := ⟨0, 0, U.zero_mem, by simp⟩
  add_mem' := by
    rintro v₁ v₂ ⟨k₁, u₁, hu₁, hv₁⟩ ⟨k₂, u₂, hu₂, hv₂⟩
    refine ⟨k₁ + k₂, (p ^ k₂ : ℕ) • u₁ + (p ^ k₁ : ℕ) • u₂,
      U.add_mem (U.nsmul_mem hu₁ _) (U.nsmul_mem hu₂ _), ?_⟩
    rw [nsmul_add, pow_add, mul_comm (p ^ k₁), mul_nsmul', hv₁, mul_comm (p ^ k₂), mul_nsmul',
      hv₂, map_add, map_nsmul, map_nsmul]
  neg_mem' := by
    rintro v ⟨k, u, hu, hv⟩
    exact ⟨k, -u, U.neg_mem hu, by rw [smul_neg, hv, map_neg]⟩

@[simp]
theorem mem_zInvPSubgroup_iff {p : ℕ} {U : AddSubgroup (ℕ →₀ ℤ)} {v : ℕ →₀ ℚ} :
    v ∈ zInvPSubgroup p U ↔
      ∃ (k : ℕ) (u : ℕ →₀ ℤ), u ∈ U ∧ (p ^ k : ℕ) • v = intToRatFinsupp u := Iff.rfl

theorem intToRatFinsupp_mem_zInvPSubgroup (p : ℕ) {U : AddSubgroup (ℕ →₀ ℤ)} {u : ℕ →₀ ℤ}
    (hu : u ∈ U) : intToRatFinsupp u ∈ zInvPSubgroup p U :=
  ⟨0, u, hu, by simp⟩

theorem intLatticeSubgroup_le_zInvPSubgroup (p : ℕ) :
    intLatticeSubgroup ≤ zInvPSubgroup p ⊤ := by
  rintro v ⟨u, rfl⟩
  exact intToRatFinsupp_mem_zInvPSubgroup p trivial

theorem zInvPSubgroup_mono (p : ℕ) {U₁ U₂ : AddSubgroup (ℕ →₀ ℤ)} (h : U₁ ≤ U₂) :
    zInvPSubgroup p U₁ ≤ zInvPSubgroup p U₂ := by
  rintro v ⟨k, u, hu, hv⟩
  exact ⟨k, u, h hu, hv⟩

/-- If $\gcd(p, q) = 1$, $v \in \mathbb{Z}[1/p] F$, and $v \in \mathbb{Z}[1/q] U$ where $U \le F$ is
a pure subgroup, then $v \in \iota(U)$. -/
theorem mem_image_of_mem_zInvPSubgroup_coprime {p q : ℕ} (hq : q ≠ 0) (hcop : Nat.Coprime p q)
    {U : AddSubgroup (ℕ →₀ ℤ)} (hpure : IsPureSubgroup U) {v : ℕ →₀ ℚ}
    (hp : v ∈ zInvPSubgroup p ⊤) (hqv : v ∈ zInvPSubgroup q U) :
    ∃ u ∈ U, intToRatFinsupp u = v := by
  obtain ⟨k₁, u₁, -, hv₁⟩ := hp
  obtain ⟨k₂, u₂, hu₂, hv₂⟩ := hqv
  have hmem : v ∈ intLatticeSubgroup :=
    coprime_nsmul_mem intLatticeSubgroup ((hcop.pow_left k₁).pow_right k₂)
      ⟨u₁, hv₁.symm⟩ ⟨u₂, hv₂.symm⟩
  obtain ⟨u, rfl⟩ := hmem
  have hqu : (q ^ k₂ : ℕ) • u = u₂ :=
    intToRatFinsupp_injective (by rw [map_nsmul, hv₂])
  refine ⟨u, (isPureSubgroup_finsupp_int_iff U).1 hpure (q ^ k₂) u (pow_ne_zero k₂ hq)
    (hqu.symm ▸ hu₂), rfl⟩

/-- The $k$-th prime number. -/
noncomputable def nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

theorem nthPrime_prime (k : ℕ) : Nat.Prime (nthPrime k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

theorem nthPrime_one_lt (k : ℕ) : 1 < nthPrime k :=
  (nthPrime_prime k).one_lt

theorem nthPrime_ne_zero (k : ℕ) : nthPrime k ≠ 0 :=
  (nthPrime_prime k).ne_zero

theorem nthPrime_injective : Function.Injective nthPrime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

theorem coprime_nthPrime_of_ne {i j : ℕ} (h : i ≠ j) :
    Nat.Coprime (nthPrime i) (nthPrime j) :=
  (nthPrime_prime i).coprime_iff_not_dvd.2 fun hdvd ↦
    h (nthPrime_injective
      (((nthPrime_prime j).eq_one_or_self_of_dvd _ hdvd).resolve_left (nthPrime_prime i).ne_one))

/-- Prime $p_0$ (`nthPrime 0`) for Lemma 19 of `[ShU]` (`main.tex:277`). -/
noncomputable abbrev primeP0 : ℕ := nthPrime 0

/-- Prime $p_1$ (`nthPrime 1`) for Lemma 19 of `[ShU]` (`main.tex:277`). -/
noncomputable abbrev primeP1 : ℕ := nthPrime 1

/-- Prime $p_2$ (`nthPrime 2`) for Lemma 19 of `[ShU]` (`main.tex:277`). -/
noncomputable abbrev primeP2 : ℕ := nthPrime 2

/-- Prime $q_n$ (`nthPrime (2 * n + 3)`) for Lemma 19 of `[ShU]` (`main.tex:277`). -/
noncomputable abbrev primeQ (n : ℕ) : ℕ := nthPrime (2 * n + 3)

/-- Prime $r_n$ (`nthPrime (2 * n + 4)`) for Lemma 19 of `[ShU]` (`main.tex:277`). -/
noncomputable abbrev primeR (n : ℕ) : ℕ := nthPrime (2 * n + 4)

/-- Predicate stating that $v \in \mathbb{N} \to_0 \mathbb{Q}$ can be cleared into the integer
lattice `intLatticeSubgroup` by a natural multiplier coprime to $p$. -/
def IsCoprimeCleared (p : ℕ) (v : ℕ →₀ ℚ) : Prop :=
  ∃ B : ℕ, Nat.Coprime B p ∧ B • v ∈ intLatticeSubgroup

theorem isCoprimeCleared_zero (p : ℕ) : IsCoprimeCleared p 0 :=
  ⟨1, Nat.coprime_one_left p, by simp [intLatticeSubgroup.zero_mem]⟩

theorem IsCoprimeCleared.add {p : ℕ} {v₁ v₂ : ℕ →₀ ℚ}
    (h₁ : IsCoprimeCleared p v₁) (h₂ : IsCoprimeCleared p v₂) :
    IsCoprimeCleared p (v₁ + v₂) := by
  obtain ⟨B₁, hcop₁, hB₁⟩ := h₁
  obtain ⟨B₂, hcop₂, hB₂⟩ := h₂
  refine ⟨B₁ * B₂, hcop₁.mul_left hcop₂, ?_⟩
  rw [nsmul_add, mul_comm B₁ B₂, mul_nsmul', mul_comm B₂ B₁, mul_nsmul']
  exact intLatticeSubgroup.add_mem
    (intLatticeSubgroup.nsmul_mem hB₁ B₂) (intLatticeSubgroup.nsmul_mem hB₂ B₁)

theorem IsCoprimeCleared.neg {p : ℕ} {v : ℕ →₀ ℚ} (h : IsCoprimeCleared p v) :
    IsCoprimeCleared p (-v) := by
  obtain ⟨B, hcop, hB⟩ := h
  exact ⟨B, hcop, by rw [smul_neg]; exact intLatticeSubgroup.neg_mem hB⟩

theorem IsCoprimeCleared.sub {p : ℕ} {v₁ v₂ : ℕ →₀ ℚ}
    (h₁ : IsCoprimeCleared p v₁) (h₂ : IsCoprimeCleared p v₂) :
    IsCoprimeCleared p (v₁ - v₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem isCoprimeCleared_of_mem_zInvPSubgroup {p q : ℕ} (hcop : Nat.Coprime q p)
    {U : AddSubgroup (ℕ →₀ ℤ)} {v : ℕ →₀ ℚ} (hv : v ∈ zInvPSubgroup q U) :
    IsCoprimeCleared p v := by
  obtain ⟨k, u, -, hku⟩ := hv
  exact ⟨q ^ k, hcop.pow_left k, ⟨u, hku.symm⟩⟩

theorem eq_zero_of_forall_pow_nsmul_isCoprimeCleared {q : ℕ} (hq : 1 < q) {v : ℕ →₀ ℚ}
    (h : ∀ m : ℕ, ∃ w : ℕ →₀ ℚ, (q ^ m : ℕ) • w = v ∧ IsCoprimeCleared q w) :
    v = 0 := by
  refine eq_zero_of_forall_pow_nsmul_coprime hq fun m ↦ ?_
  obtain ⟨w, hw, B, hcop, hBw⟩ := h m
  exact ⟨w, B, hcop, hw, hBw⟩

/-- Coordinate sum homomorphism $(\mathbb{N} \to_0 (\mathbb{N} \to_0 \mathbb{Q})) \to+
(\mathbb{N} \to_0 \mathbb{Q})$ sending $d \mapsto \sum_n d(n)$. -/
noncomputable def finsuppTotalSum : (ℕ →₀ (ℕ →₀ ℚ)) →+ (ℕ →₀ ℚ) :=
  Finsupp.liftAddHom fun _ : ℕ ↦ AddMonoidHom.id (ℕ →₀ ℚ)

@[simp]
theorem finsuppTotalSum_single (n : ℕ) (v : ℕ →₀ ℚ) :
    finsuppTotalSum (Finsupp.single n v) = v := by
  simp [finsuppTotalSum]

theorem finsuppTotalSum_eq_add_erase (d : ℕ →₀ (ℕ →₀ ℚ)) (n : ℕ) :
    finsuppTotalSum d = d n + finsuppTotalSum (d.erase n) := by
  conv_lhs => rw [← Finsupp.single_add_erase n d]
  rw [map_add, finsuppTotalSum_single]

theorem isCoprimeCleared_finsuppTotalSum {p : ℕ} {d : ℕ →₀ (ℕ →₀ ℚ)}
    (hd : ∀ n : ℕ, IsCoprimeCleared p (d n)) :
    IsCoprimeCleared p (finsuppTotalSum d) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact isCoprimeCleared_zero p
  | single_add k v w hkw _ ih =>
    rw [map_add, finsuppTotalSum_single]
    have hvk : IsCoprimeCleared p v := by
      simpa [Finsupp.notMem_support_iff.1 hkw] using hd k
    refine hvk.add (ih fun n ↦ ?_)
    by_cases hkn : k = n
    · subst hkn
      rw [Finsupp.notMem_support_iff.1 hkw]
      exact isCoprimeCleared_zero p
    · have h0 : Finsupp.single k v n = 0 := by
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
      simpa [h0] using hd n

theorem finsuppTotalSum_mem_intLatticeSubgroup {d : ℕ →₀ (ℕ →₀ ℚ)}
    (hd : ∀ n : ℕ, d n ∈ intLatticeSubgroup) :
    finsuppTotalSum d ∈ intLatticeSubgroup := by
  induction d using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact intLatticeSubgroup.zero_mem
  | single_add k v w hkw _ ih =>
    rw [map_add, finsuppTotalSum_single]
    have hvk : v ∈ intLatticeSubgroup := by
      simpa [Finsupp.notMem_support_iff.1 hkw] using hd k
    refine intLatticeSubgroup.add_mem hvk (ih fun n ↦ ?_)
    by_cases hkn : k = n
    · subst hkn
      rw [Finsupp.notMem_support_iff.1 hkw]
      exact intLatticeSubgroup.zero_mem
    · have h0 : Finsupp.single k v n = 0 := by
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
      simpa [h0] using hd n

theorem mem_intLatticeSubgroup_of_zInvPSubgroup_coprime {p q : ℕ} (hcop : Nat.Coprime p q)
    {U₁ U₂ : AddSubgroup (ℕ →₀ ℤ)} {v : ℕ →₀ ℚ}
    (hp : v ∈ zInvPSubgroup p U₁) (hq : v ∈ zInvPSubgroup q U₂) :
    v ∈ intLatticeSubgroup := by
  obtain ⟨k₁, u₁, -, hv₁⟩ := hp
  obtain ⟨k₂, u₂, -, hv₂⟩ := hq
  exact coprime_nsmul_mem intLatticeSubgroup ((hcop.pow_left k₁).pow_right k₂)
    ⟨u₁, hv₁.symm⟩ ⟨u₂, hv₂.symm⟩

end Papers.arxiv_2202_07452
