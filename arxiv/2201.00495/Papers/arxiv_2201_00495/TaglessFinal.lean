module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kiselyov, Jeremy Yallop, "let (rec)
   insertion without Effects, Lights or Magic", arXiv:2201.00495,
   https://arxiv.org/abs/2201.00495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00495.CodecSemantics

/-!
# Appendix A Tagless-Final Signatures (Figs. 4–5) and §4 MetaOCaml Interface

This module formalizes the Appendix A executable OCaml tagless-final signatures for `Base`
(Fig. 4, `main.tex` L1300–1323) and `Codec` (Fig. 5, `main.tex` L1331–1356), instantiates them
for `R`, `S`, and parametric `Codec` semantics (`baseSymR`, `baseSymS`, `codecSym`), and
formalizes the §4 MetaOCaml let(rec)-insertion combinators (`metaWithLocus`, `metaWithLocusRec`,
`metaMkGenLet`) and the `sack` Ackermann generator (`codecSack`, `main.tex` L1161–1209).

## Main definitions

* `BaseSym`, `CodecSym`, `CodecSym.toBaseSym`: tagless-final signatures (Figs. 4–5).
* `baseSymR`, `baseSymS`, `codecSym`: executable `R`, `S`, and `Codec` implementations.
* `metaWithLocus`, `metaWithLocusRec`, `metaMkGenLet`, `codecSack`: §4 MetaOCaml interface.

## Main results

* `codecSack_wellScoped`: `codecSack m` is closed and well-scoped for every `m : ℤ`.
* `taglessFinal_witness`: concrete evaluations verifying `baseSymR`, `baseSymS`, and `codecSym`
  on `t1` and `sq`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Appendix A Tagless-Final Signatures (Figs. 4–5, L1281–1379) -/

/-- Tagless-final OCaml signature of the `Base` calculus (Appendix A, Fig. 4, `main.tex`
L1300–1323). -/
structure BaseSym : Type 1 where
  /-- Semantic representation `'a repr` of `Base` expressions of type `t`. -/
  repr : BaseTy → Type
  /-- Function abstraction `lam : ('a repr -> 'b repr) -> ('a -> 'b) repr`. -/
  lam : {a b : BaseTy} → (repr a → repr b) → repr (.arrow a b)
  /-- Ordinary let-binding `let_ : 'a repr -> ('a repr -> 'b repr) -> 'b repr`. -/
  let_ : {a b : BaseTy} → repr a → (repr a → repr b) → repr b
  /-- Application `(/) : ('a -> 'b) repr -> 'a repr -> 'b repr`. -/
  app : {a b : BaseTy} → repr (.arrow a b) → repr a → repr b
  /-- Conditional `if_ : bool repr -> 'a repr -> 'a repr -> 'a repr`. -/
  if_ : {a : BaseTy} → repr .bool → repr a → repr a → repr a
  /-- Mutually recursive binding `mletrec` with `n` clauses (`idx = Fin n`). -/
  mletrec : {a w : BaseTy} → (n : ℕ) →
    ((Fin n → repr a) → (Fin n → repr a)) → ((Fin n → repr a) → repr w) → repr w
  /-- Single recursive function binding `letrec` (1-clause specialization of `mletrec`). -/
  letrec : {a b w : BaseTy} →
    (repr (.arrow a b) → repr a → repr b) → (repr (.arrow a b) → repr w) → repr w
  /-- Integer literal `int : int -> int repr`. -/
  int : ℤ → repr .int
  /-- Boolean literal `bool : bool -> bool repr`. -/
  bool : Bool → repr .bool
  /-- Successor `succ : int repr -> int repr`. -/
  succ : repr .int → repr .int
  /-- Integer addition `(+)`. -/
  add : repr .int → repr .int → repr .int
  /-- Integer subtraction `(-)`. -/
  sub : repr .int → repr .int → repr .int
  /-- Integer multiplication `(*)`. -/
  mul : repr .int → repr .int → repr .int
  /-- Integer division `(/)`. -/
  div : repr .int → repr .int → repr .int
  /-- Integer equality `(=.)`. -/
  eq : repr .int → repr .int → repr .bool

/-- Tagless-final OCaml signature of the `Codec` calculus extending `BaseSym`
(Appendix A, Fig. 5, `main.tex` L1331–1356). -/
structure CodecSym : Type 1 where
  /-- Semantic representation `'a repr` of `Codec` expressions of type `t`. -/
  repr : CodecTy → Type
  /-- Lexical locus type `locus_t` (`main.tex` L1350). -/
  locus_t : Type
  /-- Meta-level lambda abstraction. -/
  lam : {a b : CodecTy} → (repr a → repr b) → repr (.arrow a b)
  /-- Meta-level ordinary let-binding. -/
  let_ : {a b : CodecTy} → repr a → (repr a → repr b) → repr b
  /-- Meta-level application. -/
  app : {a b : CodecTy} → repr (.arrow a b) → repr a → repr b
  /-- Meta-level conditional. -/
  if_ : {a : CodecTy} → repr .bool → repr a → repr a → repr a
  /-- Meta-level mutually recursive binding `mletrec`. -/
  mletrec : {a w : CodecTy} → (n : ℕ) →
    ((Fin n → repr a) → (Fin n → repr a)) → ((Fin n → repr a) → repr w) → repr w
  /-- Meta-level single recursive function binding `letrec`. -/
  letrec : {a b w : CodecTy} →
    (repr (.arrow a b) → repr a → repr b) → (repr (.arrow a b) → repr w) → repr w
  /-- Meta-level integer literal. -/
  int : ℤ → repr .int
  /-- Meta-level boolean literal. -/
  bool : Bool → repr .bool
  /-- Meta-level successor. -/
  succ : repr .int → repr .int
  /-- Meta-level integer addition. -/
  add : repr .int → repr .int → repr .int
  /-- Meta-level integer subtraction. -/
  sub : repr .int → repr .int → repr .int
  /-- Meta-level integer multiplication. -/
  mul : repr .int → repr .int → repr .int
  /-- Meta-level integer division. -/
  div : repr .int → repr .int → repr .int
  /-- Meta-level integer equality. -/
  eq : repr .int → repr .int → repr .bool
  /-- Code lambda combinator `clam` (`main.tex` L1333). -/
  clam : {a b : BaseTy} → (repr (.code a) → repr (.code b)) → repr (.code (.arrow a b))
  /-- Local code let combinator `clet` (`main.tex` L1334). -/
  clet : {a b : BaseTy} → repr (.code a) → (repr (.code a) → repr (.code b)) → repr (.code b)
  /-- Integer code literal `cint : int -> int cd repr` (`main.tex` L1336). -/
  cint : ℤ → repr (.code .int)
  /-- Boolean code literal `cbool : bool -> bool cd repr` (`main.tex` L1337). -/
  cbool : Bool → repr (.code .bool)
  /-- Code successor `csucc` (`main.tex` L1339). -/
  csucc : repr (.code .int) → repr (.code .int)
  /-- Code addition `(+%)` (`main.tex` L1341). -/
  cadd : repr (.code .int) → repr (.code .int) → repr (.code .int)
  /-- Code subtraction `(-%)` (`main.tex` L1342). -/
  csub : repr (.code .int) → repr (.code .int) → repr (.code .int)
  /-- Code multiplication `(*%)` (`main.tex` L1343). -/
  cmul : repr (.code .int) → repr (.code .int) → repr (.code .int)
  /-- Code division. -/
  cdiv : repr (.code .int) → repr (.code .int) → repr (.code .int)
  /-- Code equality `(=%)` (`main.tex` L1344). -/
  ceq : repr (.code .int) → repr (.code .int) → repr (.code .bool)
  /-- Code application `(/%)` (`main.tex` L1346). -/
  capp : {a b : BaseTy} → repr (.code (.arrow a b)) → repr (.code a) → repr (.code b)
  /-- Code conditional `cif_` (`main.tex` L1347). -/
  cif_ : {a : BaseTy} → repr (.code .bool) → repr (.code a) → repr (.code a) → repr (.code a)
  /-- Non-recursive let-insertion locus `genlet_locus` (`main.tex` L1351). -/
  genlet_locus : {w : BaseTy} → (locus_t → repr (.code w)) → repr (.code w)
  /-- Non-recursive let-insertion `genlet` (`main.tex` L1352). -/
  genlet : {a : BaseTy} → locus_t → repr .int → repr (.code a) → repr (.code a)
  /-- Recursive let-insertion locus `genletrec_locus` (`main.tex` L1354). -/
  genletrec_locus : {w : BaseTy} → (locus_t → repr (.code w)) → repr (.code w)
  /-- Recursive let-insertion `genletrec` (`main.tex` L1355). -/
  genletrec : {a b : BaseTy} →
    locus_t → repr .int → repr (.code (.arrow a b)) → repr (.code (.arrow a b))

/-- Every `CodecSym` projects to a `BaseSym` via `BaseTy.toCodecTy`. -/
@[expose] public def CodecSym.toBaseSym (S : CodecSym) : BaseSym where
  repr t := S.repr t.toCodecTy
  lam := S.lam
  let_ := S.let_
  app := S.app
  if_ := S.if_
  mletrec := S.mletrec
  letrec := S.letrec
  int := S.int
  bool := S.bool
  succ := S.succ
  add := S.add
  sub := S.sub
  mul := S.mul
  div := S.div
  eq := S.eq

/-- Extensional `R` implementation of the Fig. 4 `BaseSym` signature backed by `DR`. -/
@[expose] public noncomputable def baseSymR : BaseSym where
  repr t := DR t
  lam {a _} f :=
    DR.ofFun (fun ρ ℓ => (mkLamR (.loc ℓ) (f (mkVarR (.loc ℓ) a))).toHom ρ ℓ)
      (fun ℓ => (mkLamR (.loc ℓ) (f (mkVarR (.loc ℓ) a))).eval_ωScottContinuous ℓ)
  let_ {a _} d₁ f :=
    DR.ofFun (fun ρ ℓ => (mkLetR (.loc ℓ) d₁ (f (mkVarR (.loc ℓ) a))).toHom ρ ℓ)
      (fun ℓ => (mkLetR (.loc ℓ) d₁ (f (mkVarR (.loc ℓ) a))).eval_ωScottContinuous ℓ)
  app := mkAppR
  if_ := mkIfR
  mletrec {a _} n rhss body :=
    DR.ofFun (fun ρ ℓ =>
      let vars : Fin n → DR a := fun i => mkVarR (.loc (i.1 :: ℓ)) a
      let bs : List (Name × DynDR) :=
        (List.finRange n).map fun i => (Name.loc (i.1 :: ℓ), ⟨a, rhss vars i⟩)
      (mkLetRecR bs (body vars)).toHom ρ ℓ)
      (fun ℓ =>
        let vars : Fin n → DR a := fun i => mkVarR (.loc (i.1 :: ℓ)) a
        let bs : List (Name × DynDR) :=
          (List.finRange n).map fun i => (Name.loc (i.1 :: ℓ), ⟨a, rhss vars i⟩)
        (mkLetRecR bs (body vars)).eval_ωScottContinuous ℓ)
  letrec {a b _} f body :=
    DR.ofFun (fun ρ ℓ =>
      let vf : DR (.arrow a b) := mkVarR (.loc (0 :: ℓ)) (.arrow a b)
      let vx : DR a := mkVarR (.loc (1 :: ℓ)) a
      let rhs : DR (.arrow a b) := mkLamR (.loc (1 :: ℓ)) (f vf vx)
      (mkLetRecR [(Name.loc (0 :: ℓ), ⟨.arrow a b, rhs⟩)] (body vf)).toHom ρ ℓ)
      (fun ℓ =>
        let vf : DR (.arrow a b) := mkVarR (.loc (0 :: ℓ)) (.arrow a b)
        let vx : DR a := mkVarR (.loc (1 :: ℓ)) a
        let rhs : DR (.arrow a b) := mkLamR (.loc (1 :: ℓ)) (f vf vx)
        (mkLetRecR [(Name.loc (0 :: ℓ), ⟨.arrow a b, rhs⟩)] (body vf)).eval_ωScottContinuous ℓ)
  int := mkIntR
  bool := mkBoolR
  succ := mkUnOpR .succ
  add := mkBinOpR .add
  sub := mkBinOpR .sub
  mul := mkBinOpR .mul
  div := mkBinOpR .div
  eq := mkBinOpR .eq

/-- Intensional `S` implementation of the Fig. 4 `BaseSym` signature backed by `DS`. -/
@[expose] public def baseSymS : BaseSym where
  repr _ := DS
  lam f := fun ρ ℓ => mkLamS (.loc ℓ) (f (mkVarS (.loc ℓ))) ρ ℓ
  let_ d₁ f := fun ρ ℓ => mkLetS (.loc ℓ) d₁ (f (mkVarS (.loc ℓ))) ρ ℓ
  app := mkAppS
  if_ := mkIfS
  mletrec n rhss body := fun ρ ℓ =>
    let vars : Fin n → DS := fun i => mkVarS (.loc (i.1 :: ℓ))
    let bs : List (Name × DS) := (List.finRange n).map fun i => (Name.loc (i.1 :: ℓ), rhss vars i)
    mkLetRecS bs (body vars) ρ ℓ
  letrec f body := fun ρ ℓ =>
    let vf : DS := mkVarS (.loc (0 :: ℓ))
    let vx : DS := mkVarS (.loc (1 :: ℓ))
    mkLetRecS [(Name.loc (0 :: ℓ), mkLamS (.loc (1 :: ℓ)) (f vf vx))] (body vf) ρ ℓ
  int := mkIntS
  bool := mkBoolS
  succ := mkUnOpS .succ
  add := mkBinOpS .add
  sub := mkBinOpS .sub
  mul := mkBinOpS .mul
  div := mkBinOpS .div
  eq := mkBinOpS .eq

/-- Helper implementing call-site-location meta-level lambda abstraction for `codecSym X`. -/
@[expose] public noncomputable def codecSymLam {X : StageTarget} {a b : CodecTy}
    (f : DC X a → DC X b) : DC X (.arrow a b) :=
  DC.ofFun (fun ρ _ =>
    ContinuousHom.ofFun
      (fun x ℓ' => (f (mkVarC (.loc ℓ') a)).toHom (ρ.insertTy (.loc ℓ') a x) (1 :: ℓ'))
      (by
        apply ωScottContinuous.of_monotone_map_ωSup
        refine ⟨fun x₁ x₂ h ℓ' =>
          ((f (mkVarC (.loc ℓ') a)).eval_ωScottContinuous (1 :: ℓ')).monotone
            ((EnvC.insertTy_ωScottContinuous (.loc ℓ') a).monotone
              (show (x₁, ρ) ≤ (x₂, ρ) from ⟨h, le_rfl⟩)), fun c => ?_⟩
        funext ℓ'
        exact (((f (mkVarC (.loc ℓ') a)).eval_ωScottContinuous (1 :: ℓ')).comp
          ((EnvC.insertTy_ωScottContinuous (.loc ℓ') a).comp
            (pair_ωScottContinuous ωScottContinuous.id
              (const_ωScottContinuous ρ)))).map_ωSup c))
    (fun _ => by
      apply ωScottContinuous.of_monotone_map_ωSup
      refine ⟨fun ρ₁ ρ₂ h x ℓ' =>
        ((f (mkVarC (.loc ℓ') a)).eval_ωScottContinuous (1 :: ℓ')).monotone
          ((EnvC.insertTy_ωScottContinuous (.loc ℓ') a).monotone
            (show (x, ρ₁) ≤ (x, ρ₂) from ⟨le_rfl, h⟩)), fun c => ?_⟩
      apply ContinuousHom.ext; intro x; funext ℓ'
      exact (((f (mkVarC (.loc ℓ') a)).eval_ωScottContinuous (1 :: ℓ')).comp
        ((EnvC.insertTy_ωScottContinuous (.loc ℓ') a).comp
          (pair_ωScottContinuous (const_ωScottContinuous x)
            ωScottContinuous.id))).map_ωSup c)

/-- Parametric `Codec` implementation of the Fig. 5 `CodecSym` signature backed by `DC X`
for any `X : StageTarget` (instantiable at `targetR` and `targetS`). -/
@[expose] public noncomputable def codecSym (X : StageTarget) : CodecSym where
  repr t := DC X t
  locus_t := Loc
  lam := codecSymLam
  let_ {a _} d₁ f :=
    DC.ofFun (fun ρ ℓ => (mkLetC (.loc ℓ) d₁ (f (mkVarC (.loc ℓ) a))).toHom ρ ℓ)
      (fun ℓ => (mkLetC (.loc ℓ) d₁ (f (mkVarC (.loc ℓ) a))).eval_ωScottContinuous ℓ)
  app := mkAppC
  if_ := mkIfC
  mletrec {a _} n rhss body :=
    DC.ofFun (fun ρ ℓ =>
      let vars : Fin n → DC X a := fun i => mkVarC (.loc (i.1 :: ℓ)) a
      let bs : List (Name × DynDC X) :=
        (List.finRange n).map fun i => (Name.loc (i.1 :: ℓ), ⟨a, rhss vars i⟩)
      (mkLetRecC bs (body vars)).toHom ρ ℓ)
      (fun ℓ =>
        let vars : Fin n → DC X a := fun i => mkVarC (.loc (i.1 :: ℓ)) a
        let bs : List (Name × DynDC X) :=
          (List.finRange n).map fun i => (Name.loc (i.1 :: ℓ), ⟨a, rhss vars i⟩)
        (mkLetRecC bs (body vars)).eval_ωScottContinuous ℓ)
  letrec {a b _} f body :=
    DC.ofFun (fun ρ ℓ =>
      let vf : DC X (.arrow a b) := mkVarC (.loc (0 :: ℓ)) (.arrow a b)
      let rhs : DC X (.arrow a b) := codecSymLam (f vf)
      (mkLetRecC [(Name.loc (0 :: ℓ), ⟨.arrow a b, rhs⟩)] (body vf)).toHom ρ ℓ)
      (fun ℓ =>
        let vf : DC X (.arrow a b) := mkVarC (.loc (0 :: ℓ)) (.arrow a b)
        let rhs : DC X (.arrow a b) := codecSymLam (f vf)
        (mkLetRecC [(Name.loc (0 :: ℓ), ⟨.arrow a b, rhs⟩)] (body vf)).eval_ωScottContinuous ℓ)
  int := mkIntC
  bool := mkBoolC
  succ := mkUnOpC .succ
  add := mkBinOpC .add
  sub := mkBinOpC .sub
  mul := mkBinOpC .mul
  div := mkBinOpC .div
  eq := mkBinOpC .eq
  clam {a b} f :=
    DC.ofFun (fun ρ ℓ =>
      let v : DC X (.code a) :=
        DC.ofFun (fun _ _ => Lifted.up (X.mkVar (.loc ℓ) a, DMap.empty))
          (fun _ => const_ωScottContinuous _)
      Lifted.bind ((f v).toHom ρ (1 :: ℓ)) fun p => Lifted.up (X.mkLam (.loc ℓ) p.1, p.2))
      (fun ℓ =>
        let v : DC X (.code a) :=
          DC.ofFun (fun _ _ => Lifted.up (X.mkVar (.loc ℓ) a, DMap.empty))
            (fun _ => const_ωScottContinuous _)
        Lifted.bind_ωScottContinuous ((f v).eval_ωScottContinuous (1 :: ℓ))
          (Lifted.up_ωScottContinuous.comp
            (pair_ωScottContinuous
              ((X.mkLam_cont (.loc ℓ) a b).comp
                (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
              (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))
  clet {a b} d₁ f :=
    DC.ofFun (fun ρ ℓ =>
      let v : DC X (.code a) :=
        DC.ofFun (fun _ _ => Lifted.up (X.mkVar (.loc ℓ) a, DMap.empty))
          (fun _ => const_ωScottContinuous _)
      Lifted.bind (d₁.toHom ρ (1 :: ℓ)) fun p₁ =>
        Lifted.bind ((f v).toHom ρ (2 :: ℓ)) fun p₂ =>
          Lifted.up (X.mkLet (.loc ℓ) p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))
      (fun ℓ =>
        let v : DC X (.code a) :=
          DC.ofFun (fun _ _ => Lifted.up (X.mkVar (.loc ℓ) a, DMap.empty))
            (fun _ => const_ωScottContinuous _)
        Lifted.bind_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ))
          (Lifted.bind_ωScottContinuous
            (((f v).eval_ωScottContinuous (2 :: ℓ)).comp prod_fst_ωScottContinuous)
            (Lifted.up_ωScottContinuous.comp
              (pair_ωScottContinuous
                ((X.mkLet_cont (.loc ℓ) a b).comp
                  (pair_ωScottContinuous
                    (prod_fst_ωScottContinuous.comp
                      (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                    (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)))
                (VMap.merge_ωScottContinuous.comp
                  (pair_ωScottContinuous
                    (prod_snd_ωScottContinuous.comp
                      (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                    (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))))
  cint n := mkCIntC (mkIntC n)
  cbool b := mkCBoolC (mkBoolC b)
  csucc := mkCUnOpC .succ
  cadd := mkCBinOpC .add
  csub := mkCBinOpC .sub
  cmul := mkCBinOpC .mul
  cdiv := mkCBinOpC .div
  ceq := mkCBinOpC .eq
  capp := mkCAppC
  cif_ := mkCIfC
  genlet_locus := mkLetLocusC
  genlet l := mkGenLetC (some l)
  genletrec_locus := mkLetRecLocusC
  genletrec l := mkGenLetRecC (some l)

/-! ### §4 MetaOCaml Let(rec)-Insertion Combinators & `sack` (L1161–1209) -/

/-- MetaOCaml `with_locus : (locus -> 'w code) -> 'w code` (§4, `main.tex` L1166). -/
@[expose] public noncomputable def metaWithLocus {X : StageTarget} {w : BaseTy}
    (body : Loc → DC X (.code w)) : DC X (.code w) :=
  mkLetLocusC body

/-- MetaOCaml `with_locus_rec : (locus_rec -> 'w code) -> 'w code` (§4, `main.tex` L1171). -/
@[expose] public noncomputable def metaWithLocusRec {X : StageTarget} {w : BaseTy}
    (body : Loc → DC X (.code w)) : DC X (.code w) :=
  mkLetRecLocusC body

/-- MetaOCaml key-polymorphic `mkgenlet` combinator (`main.tex` L1169–1170): given a recursive
locus `l` and a key encoding `encode : K → MemoKey`, wraps a recursive generator
`loop : K → DC X (.code (.arrow a b))` in memoizing `mkGenLetRecC` at every key `k`. -/
@[expose] public noncomputable def metaMkGenLet {X : StageTarget} {K : Type*} {a b : BaseTy}
    (l : Loc) (encode : K → MemoKey)
    (loop : K → DC X (.code (.arrow a b))) (k : K) : DC X (.code (.arrow a b)) :=
  mkGenLetRecC (some l) (mkIntC (encode k)) (loop k)

/-- `TypedCodec` transcription of MetaOCaml's `sack m` Ackermann generator (§4, `main.tex`
L1197–1205) using `let g = λloop. λk. genletrec l k (loop k)` applied at every recursive call. -/
@[expose] public def codecSack (m : ℤ) : TypedCodec (.code (.arrow .int .int)) :=
  let vm : TypedCodec .int := .var (srcVar "m") .int
  let vn : TypedCodec (.code .int) := .var (srcVar "n") (.code .int)
  let vk : TypedCodec .int := .var (srcVar "k") .int
  let loopTy : CodecTy := .arrow .int (.code (.arrow .int .int))
  let gTy : CodecTy := .arrow loopTy loopTy
  let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
  let vg : TypedCodec gTy := .var (srcVar "g") gTy
  let gDef : TypedCodec gTy :=
    .lam (srcVar "loop") loopTy
      (.lam (srcVar "k") .int (.genletrec (srcVar "l") vk (.app vloop vk)))
  let loopBody : TypedCodec loopTy :=
    .lam (srcVar "m") .int
      (.clam (srcVar "n") .int
        (.ite (.binOp .eq vm (.intLit 0))
          (.cBinOp .add vn (.cint (.intLit 1)))
          (.cif (.cBinOp .eq vn (.cint (.intLit 0)))
            (.capp (.app (.app vg vloop) (.binOp .sub vm (.intLit 1))) (.cint (.intLit 1)))
            (.capp (.app (.app vg vloop) (.binOp .sub vm (.intLit 1)))
              (.capp (.app (.app vg vloop) vm) (.cBinOp .sub vn (.cint (.intLit 1))))))))
  .letRecLocus (srcVar "l")
    (.letIn (srcVar "g") gDef
      (.letRec (.cons (srcVar "loop") loopBody .nil)
        (.app (.app vg vloop) (.intLit m))))

/-- `codecSack m` is closed and well-scoped for every `m : ℤ`. -/
theorem codecSack_wellScoped (m : ℤ) : (codecSack m).WellScoped (fun _ => none) ∅ := by
  have hext_eq : ∀ (Γ : Name → Option CodecTy) (x y : Name) (t : CodecTy),
      extendCtx Γ x t y = if y = x then some t else Γ y := fun _ _ _ _ => rfl
  have hext_nil : ∀ (Γ : Name → Option CodecTy), extendCtxList Γ [] = Γ := fun _ => rfl
  have hext_cons : ∀ (Γ : Name → Option CodecTy) (x : Name) (t : CodecTy)
      (bs : List (Name × CodecTy)),
      extendCtxList Γ ((x, t) :: bs) = extendCtx (extendCtxList Γ bs) x t :=
    fun _ _ _ _ => rfl
  have htypes_nil : TypedCodecBinds.nil.types = [] := rfl
  have htypes_cons : ∀ (x : Name) {t : CodecTy} (e : TypedCodec t) (bs : TypedCodecBinds),
      (TypedCodecBinds.cons x e bs).types = (x, t) :: bs.types := fun _ {_} _ _ => rfl
  unfold codecSack
  repeat
    first
    | exact Finset.mem_singleton_self _
    | trivial
    | (change _ = some _;
        exact (by simp [hext_eq, hext_nil, hext_cons, htypes_nil, htypes_cons]))
    | constructor

/-- Concrete evaluations witnessing `baseSymR`, `baseSymS`, and `codecSym` on `t1` and `sq`. -/
theorem taglessFinal_witness :
    (show DR .int from baseSymR.add (baseSymR.int 1) (baseSymR.int 2)).toHom DMap.empty [] =
      Flat.val 3 ∧
    (show DS from baseSymS.add (baseSymS.int 1) (baseSymS.int 2)) DMap.empty [] =
      Flat.val baseT1.erase ∧
    (show DC targetR .int from
      (codecSym targetR).add ((codecSym targetR).int 1) ((codecSym targetR).int 2)).toHom
      DMap.empty [] = Flat.val 3 ∧
    (show DS from baseSymS.lam (fun x => baseSymS.mul x x)) DMap.empty [] =
      Flat.val (.lam (.loc []) (.binOp .mul (.var (.loc [])) (.var (.loc [])))) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [baseSymS, mkLamS_apply, mkBinOpS_apply, mkVarS_apply, DMap.lookup_insert]

end

end Papers.arxiv_2201_00495
