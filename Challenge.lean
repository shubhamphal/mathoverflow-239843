module
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
@[expose] public section
namespace Mathoverflow239843
open CategoryTheory
open Function (Bijective Injective Surjective Exact)
open TensorProduct (tmul_add add_tmul smul_tmul' tmul_smul)
open TensorProduct.AlgebraTensorModule (assoc)
open LinearMap (lTensor rTensor ker range)
open LinearEquiv (symm_apply_apply apply_symm_apply)
open Submodule (span restrictScalars)
open Fintype (card)
open Module (finrank compHom Finite)
open IsScalarTower (of_algebraMap_smul)
open Algebra (linearMap smul_def)
open Relation (ReflTransGen)
open TrivSqZeroExt (inl inr)
open Polynomial (X derivative aeval)
open Finsupp (single comapDomain single_add)
open scoped TensorProduct
open Algebra.TensorProduct (lmul')
open ModuleCat (ofHom)
open Subtype (val)
universe u
abbrev DeltaLe1 : Type := Fin 2
instance instSmallCategoryDeltaLe1 : SmallCategory DeltaLe1 :=
  { Hom := (fun n m => Fin (n.val + 1) →o Fin (m.val + 1)), id := (fun _ => OrderHom.id), comp :=
    (fun f g => OrderHom.comp g f), id_comp := (fun _ => rfl), comp_id := (fun _ => rfl), assoc :=
    (fun _ _ _ => rfl) }
def deltaMap0 : (0 : DeltaLe1) ⟶ (1 : DeltaLe1) :=
  { toFun := (fun _ => 0), monotone' := (fun _ _ _ => le_rfl) }
def deltaMap1 : (0 : DeltaLe1) ⟶ (1 : DeltaLe1) :=
  { toFun := (fun _ => 1), monotone' := (fun _ _ _ => le_rfl) }
def sigmaMap0 : (1 : DeltaLe1) ⟶ (0 : DeltaLe1) :=
  { toFun := (fun _ => 0), monotone' := (fun _ _ _ => le_rfl) }
structure TruncCosimplicialAlg (A : Type u) [CommRing A] where
  obj : DeltaLe1 → Type u
  instCommRing : ∀ n : DeltaLe1, CommRing (obj n)
  instAlgebra : ∀ n : DeltaLe1, Algebra A (obj n)
  map : ∀ {n m : DeltaLe1}, (n ⟶ m) → @AlgHom A (obj n) (obj m) _ (instCommRing n).toSemiring
    (instCommRing m).toSemiring (instAlgebra n) (instAlgebra m)
  map_id : ∀ n : DeltaLe1, map (𝟙 n) = @AlgHom.id A (obj n) _ (instCommRing n).toSemiring
    (instAlgebra n)
  map_comp : ∀ {n m l : DeltaLe1} (f : n ⟶ m) (g : m ⟶ l), map (f ≫ g) = (map g).comp (map f)
attribute [instance] TruncCosimplicialAlg.instCommRing TruncCosimplicialAlg.instAlgebra
def TruncCosimplicialAlg.d0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : B.obj 0 →ₐ[A]
  B.obj 1 := B.map deltaMap0
def TruncCosimplicialAlg.d1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : B.obj 0 →ₐ[A]
  B.obj 1 := B.map deltaMap1
def TruncCosimplicialAlg.s0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : B.obj 1 →ₐ[A]
  B.obj 0 := B.map sigmaMap0
theorem TruncCosimplicialAlg.s0_comp_d0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  B.s0.comp B.d0 = AlgHom.id A (B.obj 0) := by sorry
theorem TruncCosimplicialAlg.s0_comp_d1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  B.s0.comp B.d1 = AlgHom.id A (B.obj 0) := by sorry
theorem TruncCosimplicialAlg.s0_d0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (b : B.obj
  0) : B.s0 (B.d0 b) = b := by sorry
theorem TruncCosimplicialAlg.s0_d1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (b : B.obj
  0) : B.s0 (B.d1 b) = b := by sorry
def pairObj (X₀ X₁ : Type u) : DeltaLe1 → Type u
  | ⟨0, _⟩ => X₀
  | ⟨1, _⟩ => X₁
instance instCommRingDeltaPairObj (B₀ B₁ : Type u) [CommRing B₀] [CommRing B₁] : ∀ n : DeltaLe1,
  CommRing (pairObj B₀ B₁ n)
  | ⟨0, _⟩ => inferInstanceAs (CommRing B₀)
  | ⟨1, _⟩ => inferInstanceAs (CommRing B₁)
instance instAlgebraDeltaPairObj (A B₀ B₁ : Type u) [CommRing A] [CommRing B₀] [CommRing B₁]
  [Algebra A B₀] [Algebra A B₁] : ∀ n : DeltaLe1, Algebra A (pairObj B₀ B₁ n)
  | ⟨0, _⟩ => inferInstanceAs (Algebra A B₀)
  | ⟨1, _⟩ => inferInstanceAs (Algebra A B₁)
def pairAlgMap {A B₀ B₁ : Type u} [CommRing A] [CommRing B₀] [CommRing B₁] [Algebra A B₀] [Algebra A
  B₁] (d0 d1 : B₀ →ₐ[A] B₁) (s0 : B₁ →ₐ[A] B₀) : ∀ {n m : DeltaLe1}, (n ⟶ m) → (pairObj B₀ B₁ n
  →ₐ[A] pairObj B₀ B₁ m)
  | ⟨0, _⟩, ⟨0, _⟩, _ => AlgHom.id A B₀
  | ⟨0, _⟩, ⟨1, _⟩, f => if (f.toFun 0).val = 0 then d0 else d1
  | ⟨1, _⟩, ⟨0, _⟩, _ => s0
  | ⟨1, _⟩, ⟨1, _⟩, f =>
      if (f.toFun 0).val = 0 then
        if (f.toFun 1).val = 0 then d0.comp s0 else AlgHom.id A B₁
      else d1.comp s0
theorem pairAlgMap_id {A B₀ B₁ : Type u} [CommRing A] [CommRing B₀] [CommRing B₁] [Algebra A B₀]
  [Algebra A B₁] (d0 d1 : B₀ →ₐ[A] B₁) (s0 : B₁ →ₐ[A] B₀) (n : DeltaLe1) : pairAlgMap d0 d1 s0 (𝟙 n)
  = AlgHom.id A (pairObj B₀ B₁ n) := by sorry
theorem pairAlgMap_comp {A B₀ B₁ : Type u} [CommRing A] [CommRing B₀] [CommRing B₁] [Algebra A B₀]
  [Algebra A B₁] (d0 d1 : B₀ →ₐ[A] B₁) (s0 : B₁ →ₐ[A] B₀) (hs0 : s0.comp d0 = AlgHom.id A B₀) (hs1 :
  s0.comp d1 = AlgHom.id A B₀) {n m l : DeltaLe1} (f : n ⟶ m) (g : m ⟶ l) : pairAlgMap d0 d1 s0 (f ≫
  g) = (pairAlgMap d0 d1 s0 g).comp (pairAlgMap d0 d1 s0 f) := by sorry
def TruncCosimplicialAlg.ofMaps {A B₀ B₁ : Type u} [CommRing A] [CommRing B₀] [CommRing B₁] [Algebra
  A B₀] [Algebra A B₁] (d0 d1 : B₀ →ₐ[A] B₁) (s0 : B₁ →ₐ[A] B₀) (hs0 : s0.comp d0 = AlgHom.id A B₀)
  (hs1 : s0.comp d1 = AlgHom.id A B₀) : TruncCosimplicialAlg A :=
  { obj := (pairObj B₀ B₁), instCommRing := (instCommRingDeltaPairObj B₀ B₁), instAlgebra :=
    (instAlgebraDeltaPairObj A B₀ B₁), map := (pairAlgMap d0 d1 s0), map_id := (pairAlgMap_id d0 d1
    s0), map_comp := (pairAlgMap_comp d0 d1 s0 hs0 hs1) }
@[instance_reducible]
noncomputable def rtMod (A R P : Type u) [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup P]
  [Module A P] : Module R (P ⊗[A] R) :=
  { smul := (fun r x => (TensorProduct.comm A P R).symm (r • TensorProduct.comm A P R x)),
    one_smul := (fun x => (congrArg (TensorProduct.comm A P R).symm (one_smul R _)).trans
    ((TensorProduct.comm A P R).symm_apply_apply x)), mul_smul := (fun r s _ => (congrArg
    (TensorProduct.comm A P R).symm (mul_smul r s _)).trans (congrArg (fun y => (TensorProduct.comm
    A P R).symm (r • y)) ((TensorProduct.comm A P R).apply_symm_apply _).symm)), smul_zero := (fun r
    => (congrArg (TensorProduct.comm A P R).symm ((congrArg (r • ·) (map_zero (TensorProduct.comm A
    P R))).trans (smul_zero r))).trans (map_zero (TensorProduct.comm A P R).symm)), smul_add := (fun
    r x y => (congrArg (TensorProduct.comm A P R).symm ((congrArg (r • ·) (map_add
    (TensorProduct.comm A P R) x y)).trans (smul_add r _ _))).trans (map_add (TensorProduct.comm A P
    R).symm _ _)), add_smul := (fun r s _ => (congrArg (TensorProduct.comm A P R).symm (add_smul r s
    _)).trans (map_add (TensorProduct.comm A P R).symm _ _)), zero_smul := (fun _ => (congrArg
    (TensorProduct.comm A P R).symm (zero_smul R _)).trans (map_zero (TensorProduct.comm A P
    R).symm)) }
noncomputable def linSemi {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (φ : R →+* S) (g : M →ₛₗ[φ] N) :
    letI : Algebra R S := φ.toAlgebra
    letI : Module S (M ⊗[R] S) := rtMod R S M
    M ⊗[R] S →ₗ[S] N :=
  letI : Algebra R S := φ.toAlgebra
  letI : Module S (M ⊗[R] S) := rtMod R S M
  letI : Module R N := compHom N φ
  letI : IsScalarTower R S N := of_algebraMap_smul fun _ _ => rfl
  let gR : M →ₗ[R] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := g.map_smul' }
  let swapS : M ⊗[R] S →ₗ[S] S ⊗[R] M :=
    { toFun := TensorProduct.comm R M S
      map_add' := map_add (TensorProduct.comm R M S)
      map_smul' := fun s x =>
        (TensorProduct.comm R M S).apply_symm_apply (s • TensorProduct.comm R M S x) }
  (LinearMap.liftBaseChange S gR).comp swapS
structure CocartMod {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) where
  obj : DeltaLe1 → Type u
  instAddCommGroup : ∀ n : DeltaLe1, AddCommGroup (obj n)
  instModule : ∀ n : DeltaLe1, Module (B.obj n) (obj n)
  map : ∀ {n m : DeltaLe1} (f : n ⟶ m), @LinearMap (B.obj n) (B.obj m) _ _ (B.map f).toRingHom (obj
    n) (obj m) (instAddCommGroup n).toAddCommMonoid (instAddCommGroup m).toAddCommMonoid
    (instModule n) (instModule m)
  map_id : ∀ (n : DeltaLe1) (x : obj n), map (𝟙 n) x = x
  map_comp : ∀ {n m l : DeltaLe1} (f : n ⟶ m) (g : m ⟶ l) (x : obj n), map (f ≫ g) x = map g (map f
    x)
  isCocartesian : ∀ {n m : DeltaLe1} (f : n ⟶ m), Bijective (@linSemi (B.obj n) (B.obj m) (obj n)
    (obj m) _ _ (instAddCommGroup n) (instModule n) (instAddCommGroup m) (instModule m) (B.map
    f).toRingHom (map f))
attribute [instance] CocartMod.instAddCommGroup CocartMod.instModule
def CocartMod.d0 {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B) : M.obj 0
  →ₛₗ[B.d0.toRingHom] M.obj 1 := M.map deltaMap0
def CocartMod.d1 {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B) : M.obj 0
  →ₛₗ[B.d1.toRingHom] M.obj 1 := M.map deltaMap1
def CocartMod.s0 {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B) : M.obj 1
  →ₛₗ[B.s0.toRingHom] M.obj 0 := M.map sigmaMap0
@[ext]
structure CocartMod.Hom {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M N : CocartMod B)
  where
  app : ∀ n : DeltaLe1, M.obj n →ₗ[B.obj n] N.obj n
  naturality : ∀ {n m : DeltaLe1} (f : n ⟶ m) (x : M.obj n), app m (M.map f x) = N.map f (app n x)
instance instCategoryCocartMod {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : Category
  (CocartMod B) where
  Hom := CocartMod.Hom
  id _ := ({ app := (fun _ => LinearMap.id), naturality := (fun _ _ => rfl) })
  comp φ ψ := ({ app := (fun n => (ψ.app n).comp (φ.app n)), naturality := (fun f x => (congrArg
    (ψ.app _) (φ.naturality f x)).trans (ψ.naturality f (φ.app _ x))) })
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
@[instance_reducible]
def pairGrp (M₀ M₁ : Type u) [AddCommGroup M₀] [AddCommGroup M₁] : ∀ n : DeltaLe1, AddCommGroup
  (pairObj M₀ M₁ n)
  | ⟨0, _⟩ => ‹AddCommGroup M₀›
  | ⟨1, _⟩ => ‹AddCommGroup M₁›
@[instance_reducible]
def pairMod {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ M₁ : Type u) [AddCommGroup
  M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] : ∀ n : DeltaLe1, @Module (B.obj
  n) (pairObj M₀ M₁ n) _ (pairGrp M₀ M₁ n).toAddCommMonoid
  | ⟨0, _⟩ => ‹Module (B.obj 0) M₀›
  | ⟨1, _⟩ => ‹Module (B.obj 1) M₁›
theorem cMap_id0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ : Type u) [AddCommGroup
  M₀] [Module (B.obj 0) M₀] (f : (0 : DeltaLe1) ⟶ 0) (r : B.obj 0) (x : M₀) : r • x = (B.map f :
  B.obj 0 →ₐ[A] B.obj 0) r • x := by sorry
theorem cMap_d0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {M₀ M₁ : Type u}
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀
  →ₛₗ[B.d0.toRingHom] M₁) (f : (0 : DeltaLe1) ⟶ 1) (h : (f.toFun 0).val = 0) (r : B.obj 0) (x : M₀)
  : fd0 (r • x) = (B.map f : B.obj 0 →ₐ[A] B.obj 1) r • fd0 x := by sorry
theorem cMap_d1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {M₀ M₁ : Type u}
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd1 : M₀
  →ₛₗ[B.d1.toRingHom] M₁) (f : (0 : DeltaLe1) ⟶ 1) (h : (f.toFun 0).val ≠ 0) (r : B.obj 0) (x : M₀)
  : fd1 (r • x) = (B.map f : B.obj 0 →ₐ[A] B.obj 1) r • fd1 x := by sorry
theorem cMap_s0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {M₀ M₁ : Type u}
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fs0 : M₁
  →ₛₗ[B.s0.toRingHom] M₀) (f : (1 : DeltaLe1) ⟶ 0) (r : B.obj 1) (x : M₁) : fs0 (r • x) = (B.map f :
  B.obj 1 →ₐ[A] B.obj 0) r • fs0 x := by sorry
theorem cMap_s0d0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {M₀ M₁ : Type u}
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀
  →ₛₗ[B.d0.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) (f : (1 : DeltaLe1) ⟶ 1) (h0 : (f.toFun
  0).val = 0) (h1 : (f.toFun 1).val = 0) (r : B.obj 1) (x : M₁) : fd0 (fs0 (r • x)) = (B.map f :
  B.obj 1 →ₐ[A] B.obj 1) r • fd0 (fs0 x) := by sorry
theorem cMap_id1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₁ : Type u) [AddCommGroup
  M₁] [Module (B.obj 1) M₁] (f : (1 : DeltaLe1) ⟶ 1) (h0 : (f.toFun 0).val = 0) (h1 : (f.toFun
  1).val ≠ 0) (r : B.obj 1) (x : M₁) : r • x = (B.map f : B.obj 1 →ₐ[A] B.obj 1) r • x := by sorry
theorem cMap_s0d1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {M₀ M₁ : Type u}
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd1 : M₀
  →ₛₗ[B.d1.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) (f : (1 : DeltaLe1) ⟶ 1) (h0 : (f.toFun
  0).val ≠ 0) (r : B.obj 1) (x : M₁) : fd1 (fs0 (r • x)) = (B.map f : B.obj 1 →ₐ[A] B.obj 1) r • fd1
  (fs0 x) := by sorry
def ofMapsMap {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ M₁ : Type u) [AddCommGroup
  M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀ →ₛₗ[B.d0.toRingHom]
  M₁) (fd1 : M₀ →ₛₗ[B.d1.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) : ∀ {n m : DeltaLe1} (f :
  n ⟶ m), @LinearMap (B.obj n) (B.obj m) _ _ (B.map f).toRingHom (pairObj M₀ M₁ n) (pairObj M₀ M₁ m)
  (pairGrp M₀ M₁ n).toAddCommMonoid (pairGrp M₀ M₁ m).toAddCommMonoid (pairMod B M₀ M₁ n) (pairMod B
  M₀ M₁ m)
  | ⟨0, _⟩, ⟨0, _⟩, f =>
      show @LinearMap (B.obj 0) (B.obj 0) _ _ (B.map f).toRingHom M₀ M₀ _ _ _ _ from
        { toFun := id, map_add' := fun _ _ => rfl, map_smul' := cMap_id0 B M₀ f }
  | ⟨0, _⟩, ⟨1, _⟩, f =>
      show @LinearMap (B.obj 0) (B.obj 1) _ _ (B.map f).toRingHom M₀ M₁ _ _ _ _ from
        if h : (f.toFun 0).val = 0 then
          { toFun := fd0, map_add' := fd0.map_add, map_smul' := cMap_d0 B fd0 f h }
        else { toFun := fd1, map_add' := fd1.map_add, map_smul' := cMap_d1 B fd1 f h }
  | ⟨1, _⟩, ⟨0, _⟩, f =>
      show @LinearMap (B.obj 1) (B.obj 0) _ _ (B.map f).toRingHom M₁ M₀ _ _ _ _ from
        { toFun := fs0, map_add' := fs0.map_add, map_smul' := cMap_s0 B fs0 f }
  | ⟨1, _⟩, ⟨1, _⟩, f =>
      show @LinearMap (B.obj 1) (B.obj 1) _ _ (B.map f).toRingHom M₁ M₁ _ _ _ _ from
        if h0 : (f.toFun 0).val = 0 then
          if h1 : (f.toFun 1).val = 0 then
            { toFun := fun x => fd0 (fs0 x)
              map_add' := fun x y => (congrArg fd0 (fs0.map_add x y)).trans (fd0.map_add _ _)
              map_smul' := cMap_s0d0 B fd0 fs0 f h0 h1 }
          else { toFun := id, map_add' := fun _ _ => rfl, map_smul' := cMap_id1 B M₁ f h0 h1 }
        else
          { toFun := fun x => fd1 (fs0 x)
            map_add' := fun x y => (congrArg fd1 (fs0.map_add x y)).trans (fd1.map_add _ _)
            map_smul' := cMap_s0d1 B fd1 fs0 f h0 }
theorem ofMaps_id {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ M₁ : Type u)
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀
  →ₛₗ[B.d0.toRingHom] M₁) (fd1 : M₀ →ₛₗ[B.d1.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) (n :
  DeltaLe1) (x : pairObj M₀ M₁ n) : ofMapsMap B M₀ M₁ fd0 fd1 fs0 (𝟙 n) x = x := by sorry
theorem ofMaps_comp {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ M₁ : Type u)
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀
  →ₛₗ[B.d0.toRingHom] M₁) (fd1 : M₀ →ₛₗ[B.d1.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) (hsd0
  : ∀ x, fs0 (fd0 x) = x) (hsd1 : ∀ x, fs0 (fd1 x) = x) {n m l : DeltaLe1} (f : n ⟶ m) (g : m ⟶ l)
  (x : pairObj M₀ M₁ n) : ofMapsMap B M₀ M₁ fd0 fd1 fs0 (f ≫ g) x = ofMapsMap B M₀ M₁ fd0 fd1 fs0 g
  (ofMapsMap B M₀ M₁ fd0 fd1 fs0 f x) := by sorry
theorem ofMaps_cocart {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ M₁ : Type u)
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀
  →ₛₗ[B.d0.toRingHom] M₁) (fd1 : M₀ →ₛₗ[B.d1.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) (hsd0
  : ∀ x, fs0 (fd0 x) = x) (hsd1 : ∀ x, fs0 (fd1 x) = x) (hd0 : Bijective (linSemi B.d0.toRingHom
  fd0)) (hd1 : Bijective (linSemi B.d1.toRingHom fd1)) {n m : DeltaLe1} (f : n ⟶ m) : (letI :=
  (pairGrp M₀ M₁ n); letI := (pairGrp M₀ M₁ m); letI := (pairMod B M₀ M₁ n); letI := (pairMod B M₀
  M₁ m); Bijective (linSemi (B.map f).toRingHom (ofMapsMap B M₀ M₁ fd0 fd1 fs0 f))) := by sorry
def CocartMod.ofMaps {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (M₀ M₁ : Type u)
  [AddCommGroup M₀] [Module (B.obj 0) M₀] [AddCommGroup M₁] [Module (B.obj 1) M₁] (fd0 : M₀
  →ₛₗ[B.d0.toRingHom] M₁) (fd1 : M₀ →ₛₗ[B.d1.toRingHom] M₁) (fs0 : M₁ →ₛₗ[B.s0.toRingHom] M₀) (hsd0
  : ∀ x, fs0 (fd0 x) = x) (hsd1 : ∀ x, fs0 (fd1 x) = x) (hd0 : Bijective (linSemi B.d0.toRingHom
  fd0)) (hd1 : Bijective (linSemi B.d1.toRingHom fd1)) : CocartMod B :=
  { obj := (pairObj M₀ M₁), instAddCommGroup := (pairGrp M₀ M₁), instModule := (pairMod B M₀ M₁),
    map := (ofMapsMap B M₀ M₁ fd0 fd1 fs0), map_id := (ofMaps_id B M₀ M₁ fd0 fd1 fs0), map_comp :=
    (ofMaps_comp B M₀ M₁ fd0 fd1 fs0 hsd0 hsd1), isCocartesian := (ofMaps_cocart B M₀ M₁ fd0 fd1 fs0
    hsd0 hsd1 hd0 hd1) }
theorem pbObj_smul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u) [AddCommGroup
  P] [Module A P] {n m : DeltaLe1} (f : n ⟶ m) (r : B.obj n) (x : P ⊗[A] B.obj n) : lTensor P (B.map
  f).toLinearMap (@SMul.smul (B.obj n) (P ⊗[A] B.obj n) (rtMod A (B.obj n) P).toSMul r x) =
  @SMul.smul (B.obj m) (P ⊗[A] B.obj m) (rtMod A (B.obj m) P).toSMul ((B.map f).toRingHom r)
  (lTensor P (B.map f).toLinearMap x) := by sorry
noncomputable def pbTrans {A : Type u} [CommRing A]
  (B : TruncCosimplicialAlg A) (P : Type u) [AddCommGroup P] [Module A P]
  {n m : DeltaLe1} (f : n ⟶ m) :
  @LinearMap (B.obj n) (B.obj m) _ _ (B.map f).toRingHom (P ⊗[A] B.obj n) (P ⊗[A] B.obj m) _ _
  (rtMod A (B.obj n) P) (rtMod A (B.obj m) P) :=
  let : Module (B.obj n) (P ⊗[A] B.obj n) := rtMod A (B.obj n) P
  let : Module (B.obj m) (P ⊗[A] B.obj m) := rtMod A (B.obj m) P
  { toFun := lTensor P (B.map f).toLinearMap
    map_add' := map_add _
    map_smul' := pbObj_smul B P f }
theorem pbObj_id {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u) [AddCommGroup
  P] [Module A P] (n : DeltaLe1) (x : P ⊗[A] B.obj n) : pbTrans B P (𝟙 n) x = x := by sorry
theorem pbObj_comp {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u) [AddCommGroup
  P] [Module A P] {n m l : DeltaLe1} (f : n ⟶ m) (g : m ⟶ l) (x : P ⊗[A] B.obj n) : pbTrans B P (f ≫
  g) x = pbTrans B P g (pbTrans B P f x) := by sorry
theorem pbObj_cocart {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u)
  [AddCommGroup P] [Module A P] {n m : DeltaLe1} (f : n ⟶ m) : (letI : Module (B.obj n) (P ⊗[A]
  B.obj n) := (rtMod A (B.obj n) P); letI : Module (B.obj m) (P ⊗[A] B.obj m) := (rtMod A (B.obj m)
  P); Bijective (linSemi (B.map f).toRingHom (pbTrans B P f))) := by sorry
noncomputable def pullbackObj {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u)
  [AddCommGroup P] [Module A P] : CocartMod B :=
  { obj := (fun n => P ⊗[A] B.obj n), instAddCommGroup := (fun _ => inferInstance), instModule :=
    (fun n => rtMod A (B.obj n) P), map := (fun f => pbTrans B P f), map_id := (pbObj_id B P),
    map_comp := (pbObj_comp B P), isCocartesian := (pbObj_cocart B P) }
theorem pbMap_smul {A P Q : Type u} [CommRing A] [AddCommGroup P] [Module A P] [AddCommGroup Q]
  [Module A Q] (B : TruncCosimplicialAlg A) (g : P →ₗ[A] Q) (n : DeltaLe1) (r : B.obj n) (x :
  (pullbackObj B P).obj n) : (rTensor (B.obj n) g (r • x) : (pullbackObj B Q).obj n) = @SMul.smul
  (B.obj n) ((pullbackObj B Q).obj n) inferInstance r (rTensor (B.obj n) g x) := by sorry
theorem pbMap_nat {A P Q : Type u} [CommRing A] [AddCommGroup P] [Module A P] [AddCommGroup Q]
  [Module A Q] (B : TruncCosimplicialAlg A) (g : P →ₗ[A] Q) {n m : DeltaLe1} (f : n ⟶ m) (x :
  (pullbackObj B P).obj n) : rTensor (B.obj m) g ((pullbackObj B P).map f x) = (pullbackObj B Q).map
  f (rTensor (B.obj n) g x) := by sorry
noncomputable def pullbackHom {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {P Q :
  ModuleCat.{u} A} (g : P ⟶ Q) : pullbackObj B P ⟶ pullbackObj B Q :=
  { app := (fun n =>
    { toFun := (rTensor (B.obj n) g.hom), map_add' := (map_add _), map_smul' := (pbMap_smul B g.hom
      n) }), naturality := (pbMap_nat B g.hom) }
theorem pbFunc_id {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : ModuleCat.{u} A) :
  pullbackHom B (𝟙 P) = 𝟙 (pullbackObj B P) := by sorry
theorem pbFunc_comp {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {P Q R : ModuleCat.{u} A}
  (g : P ⟶ Q) (h : Q ⟶ R) : pullbackHom B (g ≫ h) = pullbackHom B g ≫ pullbackHom B h := by sorry
noncomputable def pullbackFunctor {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  ModuleCat.{u} A ⥤ CocartMod B :=
  { obj := (fun P => pullbackObj B P), map := (fun g => pullbackHom B g), map_id := (pbFunc_id B),
    map_comp := (pbFunc_comp B) }
@[instance_reducible]
def restrictModuleA {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B) (n :
  DeltaLe1) : Module A (M.obj n) := compHom (M.obj n) (algebraMap A (B.obj n))
theorem globalSections_smul_mem {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M :
  CocartMod B) (a : A) {x : M.obj 0} (hx : M.d0 x = M.d1 x) : M.d0 (algebraMap A (B.obj 0) a • x) =
  M.d1 (algebraMap A (B.obj 0) a • x) := by sorry
def globalSectionsSubmodule {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A}
  (M : CocartMod B) : @Submodule A (M.obj 0) _ _ (restrictModuleA M 0) :=
  letI : Module A (M.obj 0) := restrictModuleA M 0
  { carrier := {x : M.obj 0 | M.d0 x = M.d1 x}
    add_mem' := fun {x y} (hx : M.d0 x = M.d1 x) (hy : M.d0 y = M.d1 y) =>
      ((map_add M.d0 x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add M.d1 x y).symm
    zero_mem' := (map_zero M.d0).trans (map_zero M.d1).symm
    smul_mem' := fun a _ hx => globalSections_smul_mem M a hx }
def globalSectionsMap {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A}
    {M N : CocartMod B} (φ : M ⟶ N) :
    letI : Module A (M.obj 0) := restrictModuleA M 0
    letI : Module A (N.obj 0) := restrictModuleA N 0
    globalSectionsSubmodule M →ₗ[A] globalSectionsSubmodule N :=
  letI : Module A (M.obj 0) := restrictModuleA M 0
  letI : Module A (N.obj 0) := restrictModuleA N 0
  { toFun := fun x =>
      ⟨φ.app 0 x.1, ((φ.naturality deltaMap0 x.1).symm.trans (congrArg (φ.app 1) x.2)).trans
          (φ.naturality deltaMap1 x.1)⟩
    map_add' := fun x y => Subtype.ext (map_add (φ.app 0) x.1 y.1)
    map_smul' := fun a x => Subtype.ext ((φ.app 0).map_smul (algebraMap A (B.obj 0) a) x.1) }
def globalSectionsFunctor {A : Type u} [CommRing A]
  (B : TruncCosimplicialAlg A) : CocartMod B ⥤ ModuleCat.{u} A where
  obj M := letI : Module A (M.obj 0) := restrictModuleA M 0
    ModuleCat.of A (globalSectionsSubmodule M)
  map {M N} φ := letI : Module A (M.obj 0) := restrictModuleA M 0
    letI : Module A (N.obj 0) := restrictModuleA N 0
    ofHom (globalSectionsMap φ)
  map_id _ := rfl
  map_comp _ _ := rfl
theorem unit_mem {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u) [AddCommGroup
  P] [Module A P] (p : P) : (pullbackObj B P).d0 (p ⊗ₜ[A] (1 : B.obj 0)) = (pullbackObj B P).d1 (p
  ⊗ₜ[A] (1 : B.obj 0)) := by sorry
theorem unit_smul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (P : Type u) [AddCommGroup
  P] [Module A P] (a : A) (p : P) : (a • p) ⊗ₜ[A] (1 : B.obj 0) = @SMul.smul (B.obj 0) (P ⊗[A] B.obj
  0) (rtMod A (B.obj 0) P).toSMul (algebraMap A (B.obj 0) a) (p ⊗ₜ[A] (1 : B.obj 0)) := by sorry
theorem unit_nat {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {P Q : ModuleCat.{u} A} (g :
  P ⟶ Q) : (letI : Module A ((pullbackObj B P).obj 0) := (restrictModuleA (pullbackObj B P) 0);
  letI : Module A ((pullbackObj B Q).obj 0) := (restrictModuleA (pullbackObj B Q) 0); g ≫ ofHom
  (R := A) (Y := globalSectionsSubmodule (pullbackObj B Q))
  { toFun := (fun q => ⟨q ⊗ₜ[A] 1, unit_mem B Q q⟩), map_add' := (fun x y => Subtype.ext (add_tmul x
    y 1)), map_smul' := (fun a x => Subtype.ext (unit_smul B Q a x)) } = ofHom (R := A) (Y :=
  globalSectionsSubmodule (pullbackObj B P))
  { toFun := (fun p => ⟨p ⊗ₜ[A] 1, unit_mem B P p⟩), map_add' := (fun x y => Subtype.ext (add_tmul x
    y 1)), map_smul' := (fun a x => Subtype.ext (unit_smul B P a x)) } ≫ (pullbackFunctor B ⋙
  globalSectionsFunctor B).map g) := by sorry
noncomputable def descentUnit {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  𝟭 (ModuleCat.{u} A) ⟶ pullbackFunctor B ⋙ globalSectionsFunctor B where
  app P := letI : Module A ((pullbackObj B P).obj 0) := restrictModuleA (pullbackObj B P) 0
    ofHom
      { toFun := fun p => ⟨p ⊗ₜ[A] 1, unit_mem B P p⟩
        map_add' := fun x y => Subtype.ext (add_tmul x y 1)
        map_smul' := fun a x => Subtype.ext (unit_smul B P a x) }
  naturality _ _ g := unit_nat B g
def baseDeltaHom : ∀ n : DeltaLe1, (0 : DeltaLe1) ⟶ n
  | ⟨0, _⟩ => 𝟙 0
  | ⟨1, _⟩ => deltaMap0
noncomputable def counitLin {A : Type u} [CommRing A]
    {B : TruncCosimplicialAlg A} (M : CocartMod B) (n : DeltaLe1) :
    letI : Module A (M.obj 0) := restrictModuleA M 0
    letI : Module A (M.obj n) := restrictModuleA M n
    (globalSectionsSubmodule M ⊗[A] B.obj n) →ₗ[A] M.obj n :=
  letI : Module A (M.obj 0) := restrictModuleA M 0
  letI : Module A (M.obj n) := restrictModuleA M n
  letI : IsScalarTower A (B.obj n) (M.obj n) := of_algebraMap_smul fun _ _ => rfl
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun b => b • M.map (baseDeltaHom n) x.1
          map_add' := fun b c => add_smul b c _
          map_smul' := fun a b => (congrArg (· • M.map (baseDeltaHom n) x.1) (smul_def a b)).trans
              (mul_smul (algebraMap A (B.obj n) a) b _) }
      map_add' := fun x y => LinearMap.ext fun b =>
        (congrArg (b • ·) (map_add (M.map (baseDeltaHom n)) x.1 y.1)).trans (smul_add b _ _)
      map_smul' := fun a x => LinearMap.ext fun b => (congrArg (b • ·)
          ((map_smulₛₗ (M.map (baseDeltaHom n)) (algebraMap A (B.obj 0) a) x.1).trans
            (congrArg (· • M.map (baseDeltaHom n) x.1)
              ((B.map (baseDeltaHom n)).commutes a)))).trans
          (smul_comm b (algebraMap A (B.obj n) a) (M.map (baseDeltaHom n) x.1)) }
theorem counit_smul {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B) (n :
  DeltaLe1) (r : B.obj n) (z : ((globalSectionsFunctor B ⋙ pullbackFunctor B).obj M).obj n) :
  counitLin M n (r • z) = r • counitLin M n z := by sorry
noncomputable def counitApp {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B)
  (n : DeltaLe1) : ((globalSectionsFunctor B ⋙ pullbackFunctor B).obj M).obj n →ₗ[B.obj n] M.obj
  n :=
  { toFun := (counitLin M n), map_add' := (map_add (counitLin M n)), map_smul' := (counit_smul M n)
    }
theorem counit_app_nat {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (M : CocartMod B) {n m
  : DeltaLe1} (f : n ⟶ m) (z : ((globalSectionsFunctor B ⋙ pullbackFunctor B).obj M).obj n) :
  counitApp M m (((globalSectionsFunctor B ⋙ pullbackFunctor B).obj M).map f z) = M.map f (counitApp
  M n z) := by sorry
theorem counit_nat {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {M N : CocartMod B} (φ : M
  ⟶ N) : (globalSectionsFunctor B ⋙ pullbackFunctor B).map φ ≫
  ({ app := (counitApp N),
     naturality := (counit_app_nat N) } : (globalSectionsFunctor B ⋙ pullbackFunctor B).obj N ⟶ N) =
  ({ app := (counitApp M), naturality := (counit_app_nat M) } : (globalSectionsFunctor B ⋙
  pullbackFunctor B).obj M ⟶ M) ≫ φ := by sorry
noncomputable def descentCounit {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  globalSectionsFunctor B ⋙ pullbackFunctor B ⟶ 𝟭 (CocartMod B) where
  app M := ({ app := (counitApp M), naturality := (counit_app_nat M) })
  naturality _ _ φ := counit_nat B φ
theorem adj_tri_l {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : Functor.whiskerRight
  (descentUnit B) (pullbackFunctor B) ≫ Functor.whiskerLeft (pullbackFunctor B) (descentCounit B) =
  𝟙 (𝟭 (ModuleCat.{u} A) ⋙ pullbackFunctor B) := by sorry
theorem adj_tri_r {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : Functor.whiskerLeft
  (globalSectionsFunctor B) (descentUnit B) ≫ Functor.whiskerRight (descentCounit B)
  (globalSectionsFunctor B) = 𝟙 (globalSectionsFunctor B ⋙ 𝟭 (ModuleCat.{u} A)) := by sorry
noncomputable def descentAdjunction {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  pullbackFunctor B ⊣ globalSectionsFunctor B := Adjunction.mkOfUnitCounit
  { unit := (descentUnit B), counit := (descentCounit B), left_triangle := (adj_tri_l B),
    right_triangle := (adj_tri_r B) }
def EffectiveDescent {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : Prop :=
  (pullbackFunctor B).IsEquivalence
theorem effectiveDescent_iff_unit_counit_isIso {A : Type u} [CommRing A] (B : TruncCosimplicialAlg
  A) : EffectiveDescent B ↔ IsIso (descentAdjunction B).unit ∧ IsIso (descentAdjunction B).counit :=
  by sorry
theorem effectiveDescent_iff_globalSections_isEquivalence {A : Type u} [CommRing A] (B :
  TruncCosimplicialAlg A) : EffectiveDescent B ↔ (globalSectionsFunctor B).IsEquivalence := by sorry
def UniversallyInjective {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup
  N] [Module A N] (f : M →ₗ[A] N) : Prop := ∀ (P : Type u) [AddCommGroup P] [Module A P], Injective
  (lTensor P f)
def AlgUniversallyInjective (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] : Prop :=
  UniversallyInjective (linearMap A B₀)
def augIdeal {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : Ideal (B.obj 1) := RingHom.ker
  B.s0.toRingHom
def diffMap {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : B.obj 0 →ₗ[A] B.obj 1 :=
  B.d1.toLinearMap - B.d0.toLinearMap
theorem diffMap_mem_augIdeal {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (b : B.obj 0) :
  diffMap B b ∈ (augIdeal B).restrictScalars A := by sorry
def diffToAug {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : B.obj 0 →ₗ[A] (augIdeal
  B).restrictScalars A := LinearMap.codRestrict ((augIdeal B).restrictScalars A) (diffMap B)
  (diffMap_mem_augIdeal B)
theorem ker_diffMap_le_ker_diffToAug {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : ker
  (diffMap B) ≤ ker (diffToAug B) := by sorry
def quotDiffToAug {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : (B.obj 0 ⧸ ker (diffMap
  B)) →ₗ[A] (augIdeal B).restrictScalars A := (ker (diffMap B)).liftQ (diffToAug B)
  (ker_diffMap_le_ker_diffToAug B)
noncomputable def canonicalMul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : B.obj 0 ⊗[A]
  B.obj 0 →ₐ[A] B.obj 1 := Algebra.TensorProduct.productMap B.d0 B.d1
def PureExactDifference {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) : Prop :=
  AlgUniversallyInjective A (B.obj 0) ∧ ker (diffMap B) = range (linearMap A (B.obj 0)) ∧ range
  (diffMap B) = (augIdeal B).restrictScalars A
theorem unit_isIso_iff_universallyExact {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  IsIso (descentAdjunction B).unit ↔ ∀ (P : Type u) [AddCommGroup P] [Module A P], Injective
  (lTensor P (linearMap A (B.obj 0))) ∧ Exact (lTensor P (linearMap A (B.obj 0))) (lTensor P
  (diffMap B)) := by sorry
theorem unit_isIso_iff_pure_and_quotDiff {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  IsIso (descentAdjunction B).unit ↔ AlgUniversallyInjective A (B.obj 0) ∧ ker (diffMap B) = range
  (linearMap A (B.obj 0)) ∧ UniversallyInjective (quotDiffToAug B) := by sorry
theorem effectiveDescent_imp_pureExactDifference {A : Type u} [CommRing A] {B : TruncCosimplicialAlg
  A} (h : EffectiveDescent B) : PureExactDifference B := by sorry
theorem pureExactDifference_imp_canonicalMul_surjective {A : Type u} [CommRing A] {B :
  TruncCosimplicialAlg A} (h : PureExactDifference B) : Surjective (canonicalMul B) := by sorry
theorem effectiveDescent_imp_canonicalMul_surjective {A : Type u} [CommRing A] {B :
  TruncCosimplicialAlg A} (h : EffectiveDescent B) : Surjective (canonicalMul B) := by sorry
theorem pureExactDifference_imp_unit_isIso {A : Type u} [CommRing A] {B : TruncCosimplicialAlg A} (h
  : PureExactDifference B) : IsIso (descentAdjunction B).unit := by sorry
theorem effectiveDescent_iff_pureExact_and_conservative {A : Type u} [CommRing A] (B :
  TruncCosimplicialAlg A) : EffectiveDescent B ↔ PureExactDifference B ∧ (globalSectionsFunctor
  B).ReflectsIsomorphisms := by sorry
noncomputable def smulTensor (A B₀ M : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀]
  [AddCommGroup M] [Module A M] [Module B₀ M] [IsScalarTower A B₀ M] : B₀ ⊗[A] M →ₗ[A] M :=
  TensorProduct.lift
  { toFun := fun b =>
    { toFun := (fun m => b • m), map_add' := (smul_add b), map_smul' := (fun a m => smul_comm b a m)
      }, map_add' := fun b c => LinearMap.ext fun m => add_smul b c m, map_smul' := fun a b =>
    LinearMap.ext fun m => (congrArg (· • m) (smul_def a b)).trans ((mul_smul (algebraMap A B₀ a) b
    m).trans (algebraMap_smul B₀ a (b • m))) }
noncomputable def insMidUnit (A B₀ M : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀]
  [AddCommGroup M] [Module A M] : B₀ ⊗[A] M →ₗ[A] B₀ ⊗[A] (B₀ ⊗[A] M) := lTensor B₀
  { toFun := (fun m => (1 : B₀) ⊗ₜ[A] m), map_add' := (fun x y => tmul_add 1 x y), map_smul' := (fun
    a x => tmul_smul a (1 : B₀) x) }
structure DescentDatum (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] where
  obj : Type u
  instAddCommGroup : AddCommGroup obj
  instModule : Module B₀ obj
  coact : letI : Module A obj := compHom obj (algebraMap A B₀)
    obj →ₗ[B₀] B₀ ⊗[A] obj
  counit : letI : Module A obj := compHom obj (algebraMap A B₀)
    letI : IsScalarTower A B₀ obj := of_algebraMap_smul fun _ _ => rfl
    ∀ m : obj, smulTensor A B₀ obj (coact m) = m
  cocycle : letI : Module A obj := compHom obj (algebraMap A B₀)
    letI : IsScalarTower A B₀ obj := of_algebraMap_smul fun _ _ => rfl
    ∀ m : obj, lTensor B₀ (coact.restrictScalars A) (coact m) = insMidUnit A B₀ obj (coact m)
attribute [instance] DescentDatum.instAddCommGroup DescentDatum.instModule
@[instance_reducible]
def DescentDatum.moduleA {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀] (D : DescentDatum
  A B₀) : Module A D.obj := compHom D.obj (algebraMap A B₀)
@[ext] structure DescentDatum.Hom {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀]
    (D E : DescentDatum A B₀) where
  hom : D.obj →ₗ[B₀] E.obj
  comm : letI : Module A D.obj := D.moduleA
    letI : Module A E.obj := E.moduleA
    letI : IsScalarTower A B₀ D.obj := of_algebraMap_smul fun _ _ => rfl
    letI : IsScalarTower A B₀ E.obj := of_algebraMap_smul fun _ _ => rfl
    ∀ m : D.obj, lTensor B₀ (hom.restrictScalars A) (D.coact m) = E.coact (hom m)
theorem descentDatum_comp_comm {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀] {D E F :
  DescentDatum A B₀} (f : DescentDatum.Hom D E) (g : DescentDatum.Hom E F) (m : D.obj) : (letI :
     (Module A D.obj) := (D.moduleA); letI : (Module A F.obj) := (F.moduleA); letI :
  (IsScalarTower A B₀ D.obj) := (of_algebraMap_smul fun _ _ => rfl); letI : (IsScalarTower A B₀
  F.obj) :=
  (of_algebraMap_smul fun _ _ => rfl); lTensor B₀ ((g.hom.comp f.hom).restrictScalars A) (D.coact m)
  = F.coact (g.hom (f.hom m))) := by sorry
theorem descentDatum_id_comm {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀] (D :
  DescentDatum A B₀) (m : D.obj) : (letI : Module A D.obj := (D.moduleA); letI : (IsScalarTower A B₀
  D.obj) := (of_algebraMap_smul fun _ _ => rfl); lTensor B₀ ((LinearMap.id : D.obj →ₗ[B₀]
  D.obj).restrictScalars A) (D.coact m) = D.coact m) := by sorry
instance instCategoryDescentDatum (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
  Category (DescentDatum A B₀) :=
  { Hom := (DescentDatum.Hom), id := (fun D =>
    { hom := (LinearMap.id), comm := (descentDatum_id_comm D) }), comp := (fun f g =>
    { hom := (g.hom.comp f.hom), comm := (descentDatum_comp_comm f g) }), id_comp := (fun _ => rfl),
    comp_id := (fun _ => rfl), assoc := (fun _ _ _ => rfl) }
def PbCarrier (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] [AddCommGroup P] [Module A
  P] : Type u := P ⊗[A] B₀
noncomputable instance instAddCommGroupPullbackCarrier (A B₀ P : Type u) [CommRing A] [CommRing B₀]
  [Algebra A B₀] [AddCommGroup P] [Module A P] : AddCommGroup (PbCarrier A B₀ P) := inferInstanceAs
  (AddCommGroup (P ⊗[A] B₀))
noncomputable instance instModulePullbackCarrier (A B₀ P : Type u) [CommRing A] [CommRing B₀]
  [Algebra A B₀] [AddCommGroup P] [Module A P] : Module B₀ (PbCarrier A B₀ P) := rtMod A B₀ P
theorem pbCoact_smul_aux (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] [AddCommGroup
  P] [Module A P] (a : A) (p : P) : (show PbCarrier A B₀ P from (a • p) ⊗ₜ[A] (1 : B₀)) =
  (algebraMap A B₀ a) • (show PbCarrier A B₀ P from p ⊗ₜ[A] (1 : B₀)) := by sorry
noncomputable def pbCoactA (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup P] [Module A P] :
    letI : Module A (PbCarrier A B₀ P) := compHom (PbCarrier A B₀ P) (algebraMap A B₀)
    P ⊗[A] B₀ →ₗ[A] B₀ ⊗[A] PbCarrier A B₀ P :=
  letI : Module A (PbCarrier A B₀ P) := compHom (PbCarrier A B₀ P) (algebraMap A B₀)
  TensorProduct.lift
    { toFun := fun p =>
        { toFun := fun b => b ⊗ₜ[A] (show PbCarrier A B₀ P from p ⊗ₜ[A] (1 : B₀))
          map_add' := fun b c => add_tmul b c _
          map_smul' := fun a b => smul_tmul' a b _ }
      map_add' := fun p q => LinearMap.ext fun b =>
        (congrArg (fun x : PbCarrier A B₀ P => b ⊗ₜ[A] x) (add_tmul p q (1 : B₀))).trans
          (tmul_add b _ _)
      map_smul' := fun a p => LinearMap.ext fun b =>
        (congrArg (fun x : PbCarrier A B₀ P => b ⊗ₜ[A] x) (pbCoact_smul_aux A B₀ P a p)).trans
          (tmul_smul a b (show PbCarrier A B₀ P from p ⊗ₜ[A] (1 : B₀))) }
theorem pbCoact_smul (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] [AddCommGroup P]
  [Module A P] (r : B₀) (z : PbCarrier A B₀ P) : (letI : Module A (PbCarrier A B₀ P) := (compHom
  (PbCarrier A B₀ P) (algebraMap A B₀)); pbCoactA A B₀ P (r • z) = r • pbCoactA A B₀ P z) := by
  sorry
theorem pbCoact_counit (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] [AddCommGroup P]
  [Module A P] (z : PbCarrier A B₀ P) : (letI : Module A (PbCarrier A B₀ P) := (compHom (PbCarrier A
  B₀ P) (algebraMap A B₀)); letI : IsScalarTower A B₀ (PbCarrier A B₀ P) := (of_algebraMap_smul fun
  _ _ => rfl); smulTensor A B₀ (PbCarrier A B₀ P) (pbCoactA A B₀ P z) = z) := by sorry
theorem pbCoact_cocycle (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] [AddCommGroup P]
  [Module A P] (z : PbCarrier A B₀ P) : (letI : Module A (PbCarrier A B₀ P) := (compHom (PbCarrier A
  B₀ P) (algebraMap A B₀)); letI : IsScalarTower A B₀ (PbCarrier A B₀ P) := (of_algebraMap_smul fun
  _ _ => rfl); let co : PbCarrier A B₀ P →ₗ[B₀] B₀ ⊗[A] PbCarrier A B₀ P :=
  ({ toFun := (pbCoactA A B₀ P), map_add' := (map_add (pbCoactA A B₀ P)),
     map_smul' := (pbCoact_smul A B₀ P) }); lTensor B₀
  (co.restrictScalars A) (co z) = insMidUnit A B₀ (PbCarrier A B₀ P) (co z)) := by sorry
noncomputable def pbDatum (A B₀ P : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀]
  [AddCommGroup P] [Module A P] : DescentDatum A B₀ where
  obj := PbCarrier A B₀ P
  instAddCommGroup := inferInstance
  instModule := inferInstance
  coact := letI : Module A (PbCarrier A B₀ P) :=
      compHom (PbCarrier A B₀ P) (algebraMap A B₀)
    { toFun := pbCoactA A B₀ P
      map_add' := map_add (pbCoactA A B₀ P)
      map_smul' := pbCoact_smul A B₀ P }
  counit := pbCoact_counit A B₀ P
  cocycle := pbCoact_cocycle A B₀ P
theorem pbDatum_smul (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] {P Q : Type u}
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] (g : P →ₗ[A] Q) (r : B₀) (z : (pbDatum
  A B₀ P).obj) : (rTensor B₀ g (r • z) : (pbDatum A B₀ Q).obj) = @SMul.smul B₀ (pbDatum A B₀ Q).obj
  inferInstance r (rTensor B₀ g z) := by sorry
theorem pbDatum_comm (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] {P Q : Type u}
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] (g : P →ₗ[A] Q) (z : (pbDatum A B₀
  P).obj) : (letI : Module A (pbDatum A B₀ P).obj := ((pbDatum A B₀ P).moduleA); letI : (Module A
  (pbDatum A B₀ Q).obj) := ((pbDatum A B₀ Q).moduleA); letI : (IsScalarTower A B₀ (pbDatum A B₀
  P).obj) := (of_algebraMap_smul fun _ _ => rfl); letI : (IsScalarTower A B₀ (pbDatum A B₀
  Q).obj) :=
  (of_algebraMap_smul fun _ _ => rfl); let gB : (pbDatum A B₀ P).obj →ₗ[B₀] (pbDatum A B₀ Q).obj :=
  ({ toFun := (rTensor B₀ g), map_add' := (map_add _), map_smul' := (pbDatum_smul A B₀ g) });
  lTensor B₀ (gB.restrictScalars A) ((pbDatum A B₀ P).coact z) = (pbDatum A B₀ Q).coact (gB z)) :=
  by sorry
noncomputable def pbDatumHom (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] {P Q :
  ModuleCat.{u} A} (g : P ⟶ Q) : pbDatum A B₀ P ⟶ pbDatum A B₀ Q :=
  { hom := ({ toFun := (rTensor B₀ g.hom), map_add' := (map_add _), map_smul' := (pbDatum_smul A B₀
    g.hom) }), comm := (pbDatum_comm A B₀ g.hom) }
theorem pbDatum_id (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] (P : ModuleCat.{u} A) :
  pbDatumHom A B₀ (𝟙 P) = 𝟙 (pbDatum A B₀ P) := by sorry
theorem pbDatum_comp (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] {P Q R :
  ModuleCat.{u} A} (g : P ⟶ Q) (h : Q ⟶ R) : pbDatumHom A B₀ (g ≫ h) = pbDatumHom A B₀ g ≫
  pbDatumHom A B₀ h := by sorry
noncomputable def descentPullback (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
  ModuleCat.{u} A ⥤ DescentDatum A B₀ :=
  { obj := (fun P => pbDatum A B₀ P), map := (fun g => pbDatumHom A B₀ g), map_id := (pbDatum_id A
    B₀), map_comp := (pbDatum_comp A B₀) }
def liftBal {R : Type u} [CommSemiring R] {M N : Type u} {P : Type*} [AddCommMonoid M]
  [AddCommMonoid N] [AddCommGroup P] [Module R M] [Module R N] (f : M → N →+ P) (hadd : ∀ m₁ m₂ n, f
  (m₁ + m₂) n = f m₁ n + f m₂ n) (hsmul : ∀ (r : R) m n, f (r • m) n = f m (r • n)) : M ⊗[R] N →+
  P := TensorProduct.liftAddHom
  { toFun := (f), map_zero' := (DFunLike.ext _ _ fun n => add_left_cancel ((hadd 0 0 n).symm.trans
    ((congrArg (fun m => f m n) (zero_add (0 : M))).trans (add_zero (f 0 n)).symm))), map_add' :=
    (fun m₁ m₂ => DFunLike.ext _ _ fun n => hadd m₁ m₂ n) } hsmul
theorem olivier_pure_descent_iff (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
  (descentPullback A B₀).IsEquivalence ↔ AlgUniversallyInjective A B₀ := by sorry
theorem resCoact_smul_r {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A
  (B.obj 0)) (b : B.obj 0) (a : A) (m : D.obj) : (letI : Algebra (B.obj 0) (B.obj 1) :=
  (B.d1.toAlgebra); (algebraMap A (B.obj 0) a • m) ⊗ₜ[B.obj 0] B.d0 b = @SMul.smul (B.obj 1) (D.obj
  ⊗[B.obj 0] B.obj 1) (rtMod (B.obj 0) (B.obj 1) D.obj).toSMul (algebraMap A (B.obj 1) a) (m
  ⊗ₜ[B.obj 0] B.d0 b)) := by sorry
theorem resCoact_smul_l {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A
  (B.obj 0)) (a : A) (b : B.obj 0) (m : D.obj) : (letI : Algebra (B.obj 0) (B.obj 1) :=
  (B.d1.toAlgebra); m ⊗ₜ[B.obj 0] B.d0 (a • b) = @SMul.smul (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1)
  (rtMod (B.obj 0) (B.obj 1) D.obj).toSMul (algebraMap A (B.obj 1) a) (m ⊗ₜ[B.obj 0] B.d0 b)) := by
  sorry
noncomputable def resCoact {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A)
    (D : DescentDatum A (B.obj 0)) :
    letI : Module A D.obj := D.moduleA
    letI : Algebra (B.obj 0) (B.obj 1) := B.d1.toAlgebra
    letI : Module (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1) := rtMod (B.obj 0) (B.obj 1) D.obj
    letI : Module A (D.obj ⊗[B.obj 0] B.obj 1) :=
      compHom (D.obj ⊗[B.obj 0] B.obj 1) (algebraMap A (B.obj 1))
    B.obj 0 ⊗[A] D.obj →ₗ[A] D.obj ⊗[B.obj 0] B.obj 1 :=
  letI : Module A D.obj := D.moduleA
  letI : Algebra (B.obj 0) (B.obj 1) := B.d1.toAlgebra
  letI : Module (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1) := rtMod (B.obj 0) (B.obj 1) D.obj
  letI : Module A (D.obj ⊗[B.obj 0] B.obj 1) :=
    compHom (D.obj ⊗[B.obj 0] B.obj 1) (algebraMap A (B.obj 1))
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun m => m ⊗ₜ[B.obj 0] B.d0 b
          map_add' := fun x y => add_tmul x y _
          map_smul' := fun a m => resCoact_smul_r B D b a m }
      map_add' := fun b c => LinearMap.ext fun m =>
        (congrArg (m ⊗ₜ[B.obj 0] ·) (map_add B.d0 b c)).trans (tmul_add m _ _)
      map_smul' := fun a b => LinearMap.ext fun m => resCoact_smul_l B D a b m }
theorem resS0_bal {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj
  0)) (r : B.obj 0) (m : D.obj) (y : B.obj 1) : B.s0 y • (r • m) = B.s0 (B.d1 r * y) • m := by sorry
def resS0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj 0)) :
    letI : Algebra (B.obj 0) (B.obj 1) := B.d1.toAlgebra
    (D.obj ⊗[B.obj 0] B.obj 1) →+ D.obj :=
  @liftBal (B.obj 0) _ D.obj (B.obj 1) D.obj _ _ _ _ B.d1.toAlgebra.toModule (fun m =>
      { toFun := fun y => B.s0 y • m
        map_zero' := (congrArg (· • m) (map_zero B.s0)).trans (zero_smul _ m)
        map_add' := fun y₁ y₂ => (congrArg (· • m) (map_add B.s0 y₁ y₂)).trans (add_smul _ _ m) })
    (fun m₁ m₂ y => smul_add (B.s0 y) m₁ m₂)
    (fun r m y => resS0_bal B D r m y)
abbrev ResObj1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj 0))
  : Type u := @TensorProduct (B.obj 0) _ D.obj (B.obj 1) _ _ _ B.d1.toAlgebra.toModule
theorem resCoact_add {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A
  (B.obj 0)) : (letI : Module A D.obj := (D.moduleA); letI : Algebra (B.obj 0) (B.obj 1) :=
  (B.d1.toAlgebra); ∀ u v : B.obj 0 ⊗[A] D.obj, resCoact B D (u + v) = resCoact B D u + resCoact B D
  v) := by sorry
theorem resFd0_smul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A
  (B.obj 0)) (r : B.obj 0) (m : D.obj) : (letI : Module A D.obj := (D.moduleA); letI : (Algebra
  (B.obj 0) (B.obj 1)) := (B.d1.toAlgebra); resCoact B D (D.coact (r • m)) = @SMul.smul (B.obj 1)
  (D.obj ⊗[B.obj 0] B.obj 1) (rtMod (B.obj 0) (B.obj 1) D.obj).toSMul (B.d0 r) (resCoact B D
  (D.coact m))) := by sorry
theorem resFd1_smul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A
  (B.obj 0)) (r : B.obj 0) (m : D.obj) : (letI : Algebra (B.obj 0) (B.obj 1) := (B.d1.toAlgebra); (r
  • m) ⊗ₜ[B.obj 0] (1 : B.obj 1) = @SMul.smul (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1) (rtMod (B.obj 0)
  (B.obj 1) D.obj).toSMul (B.d1 r) (m ⊗ₜ[B.obj 0] (1 : B.obj 1))) := by sorry
theorem resFs0_smul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A
  (B.obj 0)) (y : B.obj 1) : (letI : Algebra (B.obj 0) (B.obj 1) := (B.d1.toAlgebra); ∀ z : D.obj
  ⊗[B.obj 0] B.obj 1, resS0 B D (@SMul.smul (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1) (rtMod (B.obj 0)
  (B.obj 1) D.obj).toSMul y z) = B.s0 y • resS0 B D z) := by sorry
theorem resFs0_fd0 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj
  0)) (m : D.obj) : (letI : Module A D.obj := (D.moduleA); letI : Algebra (B.obj 0) (B.obj 1) :=
  (B.d1.toAlgebra); resS0 B D (resCoact B D (D.coact m)) = m) := by sorry
theorem resFs0_fd1 {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj
  0)) (m : D.obj) : (letI : Algebra (B.obj 0) (B.obj 1) := (B.d1.toAlgebra); resS0 B D (m ⊗ₜ[B.obj
  0] (1 : B.obj 1)) = m) := by sorry
theorem resD0_bij {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj
  0)) : (letI : Module A D.obj := (D.moduleA); letI : Algebra (B.obj 0) (B.obj 1) :=
  (B.d1.toAlgebra); letI : Module (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1) := (rtMod (B.obj 0) (B.obj 1)
  D.obj); Bijective (linSemi B.d0.toRingHom
  ({ toFun := (fun x => resCoact B D (D.coact x)), map_add' := (fun x y => (congrArg (resCoact B D)
       (map_add D.coact x y)).trans (map_add (resCoact B D) _ _)),
     map_smul' := (resFd0_smul B D) } : D.obj →ₛₗ[B.d0.toRingHom] (D.obj ⊗[B.obj 0] B.obj
  1)))) := by sorry
theorem resD1_bij {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj
  0)) : (letI : Algebra (B.obj 0) (B.obj 1) := (B.d1.toAlgebra); letI : Module (B.obj 1) (D.obj
  ⊗[B.obj 0] B.obj 1) := (rtMod (B.obj 0) (B.obj 1) D.obj); Bijective (linSemi B.d1.toRingHom
  ({ toFun := (fun x => x ⊗ₜ[B.obj 0] (1 : B.obj 1)), map_add' := (fun x y => add_tmul x y 1),
     map_smul' := (resFd1_smul B D) } : D.obj →ₛₗ[B.d1.toRingHom] (D.obj ⊗[B.obj 0] B.obj 1)))) :=
     by
  sorry
noncomputable def resObj {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A)
  (D : DescentDatum A (B.obj 0)) : CocartMod B :=
  let ag1 : AddCommGroup (ResObj1 B D) :=
    @TensorProduct.addCommGroup (B.obj 0) _ D.obj (B.obj 1) _ _ _ B.d1.toAlgebra.toModule
  let mod1 : @Module (B.obj 1) (ResObj1 B D) _ ag1.toAddCommMonoid :=
    @rtMod (B.obj 0) (B.obj 1) D.obj _ _ B.d1.toAlgebra _ _
  let fd0 : @LinearMap (B.obj 0) (B.obj 1) _ _ B.d0.toRingHom D.obj (ResObj1 B D)
      _ ag1.toAddCommMonoid _ mod1 :=
    @LinearMap.mk (B.obj 0) (B.obj 1) _ _ B.d0.toRingHom D.obj (ResObj1 B D)
      _ ag1.toAddCommMonoid _ mod1
      { toFun := fun m => resCoact B D (D.coact m)
        map_add' := fun x y => (congrArg (resCoact B D) (D.coact.toAddHom.map_add' x y)).trans
            (resCoact_add B D (D.coact x) (D.coact y)) }
      (resFd0_smul B D)
  let fd1 : @LinearMap (B.obj 0) (B.obj 1) _ _ B.d1.toRingHom D.obj (ResObj1 B D)
      _ ag1.toAddCommMonoid _ mod1 :=
    @LinearMap.mk (B.obj 0) (B.obj 1) _ _ B.d1.toRingHom D.obj (ResObj1 B D)
      _ ag1.toAddCommMonoid _ mod1
      { toFun := fun m =>
          @TensorProduct.tmul (B.obj 0) _ D.obj (B.obj 1) _ _ _
            B.d1.toAlgebra.toModule m (1 : B.obj 1)
        map_add' := fun x y => @add_tmul (B.obj 0) _ D.obj (B.obj 1) _ _ _
            B.d1.toAlgebra.toModule x y 1 }
      (resFd1_smul B D)
  let fs0 : @LinearMap (B.obj 1) (B.obj 0) _ _ B.s0.toRingHom (ResObj1 B D) D.obj
      ag1.toAddCommMonoid _ mod1 _ :=
    @LinearMap.mk (B.obj 1) (B.obj 0) _ _ B.s0.toRingHom (ResObj1 B D) D.obj
      ag1.toAddCommMonoid _ mod1 _
      { toFun := fun z => resS0 B D z
        map_add' := fun x y => (resS0 B D).map_add' x y }
      (resFs0_smul B D)
  @CocartMod.ofMaps A _ B D.obj (ResObj1 B D) _ _ ag1 mod1
    fd0 fd1 fs0 (resFs0_fd0 B D) (resFs0_fd1 B D)
    (@resD0_bij A _ B D) (@resD1_bij A _ B D)
theorem resHom_smul {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {D E : DescentDatum A
  (B.obj 0)} (g : D ⟶ E) (y : B.obj 1) : (letI : Algebra (B.obj 0) (B.obj 1) := (B.d1.toAlgebra); ∀
  z : D.obj ⊗[B.obj 0] B.obj 1, rTensor (B.obj 1) g.hom (@SMul.smul (B.obj 1) (D.obj ⊗[B.obj 0]
  B.obj 1) (rtMod (B.obj 0) (B.obj 1) D.obj).toSMul y z) = @SMul.smul (B.obj 1) (E.obj ⊗[B.obj 0]
  B.obj 1) (rtMod (B.obj 0) (B.obj 1) E.obj).toSMul y (rTensor (B.obj 1) g.hom z)) := by sorry
noncomputable def resHomApp {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A)
    {D E : DescentDatum A (B.obj 0)} (g : D ⟶ E) :
    ∀ k : DeltaLe1, (resObj B D).obj k →ₗ[B.obj k] (resObj B E).obj k
  | ⟨0, _⟩ => g.hom
  | ⟨1, _⟩ =>
      letI : Algebra (B.obj 0) (B.obj 1) := B.d1.toAlgebra
      letI : Module (B.obj 1) (D.obj ⊗[B.obj 0] B.obj 1) := rtMod (B.obj 0) (B.obj 1) D.obj
      letI : Module (B.obj 1) (E.obj ⊗[B.obj 0] B.obj 1) := rtMod (B.obj 0) (B.obj 1) E.obj
      show (D.obj ⊗[B.obj 0] B.obj 1) →ₗ[B.obj 1] (E.obj ⊗[B.obj 0] B.obj 1) from
        { toFun := rTensor (B.obj 1) g.hom
          map_add' := map_add _
          map_smul' := resHom_smul B g }
theorem resHom_nat {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {D E : DescentDatum A
  (B.obj 0)} (g : D ⟶ E) {n m : DeltaLe1} (f : n ⟶ m) (z : (resObj B D).obj n) : resHomApp B g m
  ((resObj B D).map f z) = (resObj B E).map f (resHomApp B g n z) := by sorry
noncomputable def resHom {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {D E : DescentDatum
  A (B.obj 0)} (g : D ⟶ E) : resObj B D ⟶ resObj B E :=
  { app := (resHomApp B g), naturality := (resHom_nat B g) }
theorem resFunc_id {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) (D : DescentDatum A (B.obj
  0)) : resHom B (𝟙 D) = 𝟙 (resObj B D) := by sorry
theorem resFunc_comp {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) {D E F : DescentDatum A
  (B.obj 0)} (g : D ⟶ E) (h : E ⟶ F) : resHom B (g ≫ h) = resHom B g ≫ resHom B h := by sorry
noncomputable def restrictionFunctor {A : Type u} [CommRing A] (B : TruncCosimplicialAlg A) :
  DescentDatum A (B.obj 0) ⥤ CocartMod B :=
  { obj := (fun D => resObj B D), map := (fun g => resHom B g), map_id := (resFunc_id B),
    map_comp := (resFunc_comp B) }
theorem effectiveDescent_iff_pure_and_restriction_equiv {A : Type u} [CommRing A] (B :
  TruncCosimplicialAlg A) : EffectiveDescent B ↔ AlgUniversallyInjective A (B.obj 0) ∧
  (restrictionFunctor B).IsEquivalence := by sorry
noncomputable def cosk0 (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
  TruncCosimplicialAlg A := TruncCosimplicialAlg.ofMaps (Algebra.TensorProduct.includeLeft : B₀
  →ₐ[A] B₀ ⊗[A] B₀) (Algebra.TensorProduct.includeRight : B₀ →ₐ[A] B₀ ⊗[A] B₀) (lmul' A (S := B₀))
  (cosk0_s0_d0 A B₀) (cosk0_s0_d1 A B₀) where
  cosk0_s0_d0 (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
    (lmul' A (S := B₀)).comp (Algebra.TensorProduct.includeLeft : B₀ →ₐ[A] B₀ ⊗[A] B₀) =
      AlgHom.id A B₀ := AlgHom.ext fun b => mul_one b
  cosk0_s0_d1 (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
    (lmul' A (S := B₀)).comp (Algebra.TensorProduct.includeRight : B₀ →ₐ[A] B₀ ⊗[A] B₀) =
      AlgHom.id A B₀ := AlgHom.ext fun b => one_mul b
abbrev CokerAlgebraMap (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] : Type u := B₀ ⧸
  range (linearMap A B₀)
theorem cosk0_restriction_isEquivalence_of_coker_tensor_subsingleton (A B₀ : Type u) [CommRing A]
  [CommRing B₀] [Algebra A B₀] (hQ : Subsingleton (CokerAlgebraMap A B₀ ⊗[A] CokerAlgebraMap A B₀))
  : (restrictionFunctor (cosk0 A B₀)).IsEquivalence := by sorry
theorem cosk0_effectiveDescent_iff (A B₀ : Type u) [CommRing A] [CommRing B₀] [Algebra A B₀] :
  EffectiveDescent (cosk0 A B₀) ↔ AlgUniversallyInjective A B₀ ∧ Subsingleton (CokerAlgebraMap A B₀
  ⊗[A] CokerAlgebraMap A B₀) := by sorry
theorem cosk0_effectiveDescent_iff_pureExactDifference (A B₀ : Type u) [CommRing A] [CommRing B₀]
  [Algebra A B₀] : EffectiveDescent (cosk0 A B₀) ↔ PureExactDifference (cosk0 A B₀) := by sorry
theorem cosk0_effectiveDescent_iff_bijective_of_finite (A B₀ : Type u) [CommRing A] [CommRing B₀]
  [Algebra A B₀] [Finite A B₀] : EffectiveDescent (cosk0 A B₀) ↔ Bijective (algebraMap A B₀) := by
  sorry
theorem prodSelf_cosk0_not_effectiveDescent (A : Type u) [CommRing A] [Nontrivial A] : ¬
  EffectiveDescent (cosk0 A (A × A)) := by sorry
theorem dualNumbers_cosk0_not_effectiveDescent (A : Type u) [CommRing A] [Nontrivial A] : ¬
  EffectiveDescent (cosk0 A (TrivSqZeroExt A A)) := by sorry
theorem cosk0_effectiveDescent_iff_bijective_of_projective_coker (A B₀ : Type u) [CommRing A]
  [CommRing B₀] [Algebra A B₀] [Module.Projective A (CokerAlgebraMap A B₀)] : EffectiveDescent
  (cosk0 A B₀) ↔ Bijective (algebraMap A B₀) := by sorry
theorem cosk0_effectiveDescent_iff_bijective_of_field (k B₀ : Type u) [Field k] [CommRing B₀]
  [Algebra k B₀] : EffectiveDescent (cosk0 k B₀) ↔ Bijective (algebraMap k B₀) := by sorry
theorem cosk0_effectiveDescent_iff_bijective_of_domain_flat (A B₀ : Type u) [CommRing A] [IsDomain
  A] [CommRing B₀] [Algebra A B₀] [Module.Flat A B₀] : EffectiveDescent (cosk0 A B₀) ↔ Bijective
  (algebraMap A B₀) := by sorry
abbrev RatModInt : Type := CokerAlgebraMap ℤ ℚ
instance instModuleIntOpRatModInt : Module ℤᵐᵒᵖ RatModInt := compHom RatModInt
  { toFun := (MulOpposite.unop), map_one' := (rfl), map_mul' := (fun x y => Int.mul_comm y.unop
    x.unop), map_zero' := (rfl), map_add' := (fun _ _ => rfl) }
instance instIsCentralScalarIntRatModInt : IsCentralScalar ℤ RatModInt := ⟨fun _ _ => rfl⟩
abbrev IntRatModIntAlg : Type := TrivSqZeroExt ℤ RatModInt
theorem intRatModIntCosk0_effectiveDescent : EffectiveDescent (cosk0 ℤ IntRatModIntAlg) ∧ ¬
  Surjective (algebraMap ℤ IntRatModIntAlg) ∧ (cosk0 ℤ IntRatModIntAlg).d0 ≠ (cosk0 ℤ
  IntRatModIntAlg).d1 ∧ ¬ Module.Flat ℤ IntRatModIntAlg := by sorry
abbrev SqZeroCountableRing : Type := MvPolynomial ℕ ℤ ⧸ Ideal.span {p : MvPolynomial ℕ ℤ | ∃ n : ℕ,
  p = MvPolynomial.X n ^ 2}
noncomputable def sqZeroGen (n : ℕ) : SqZeroCountableRing := Ideal.Quotient.mk _ (MvPolynomial.X n)
abbrev SqZeroChainMod : Type := (ℕ →₀ SqZeroCountableRing) ⧸ span SqZeroCountableRing {v : ℕ →₀
  SqZeroCountableRing | ∃ n : ℕ, v = single n 1 - sqZeroGen n • single (n + 1) 1}
abbrev FaithfullyFlatCosk0Alg : Type := TrivSqZeroExt SqZeroCountableRing SqZeroChainMod
theorem faithfullyFlatNonIsoCosk0_effectiveDescent : EffectiveDescent (cosk0 SqZeroCountableRing
  FaithfullyFlatCosk0Alg) ∧ Module.FaithfullyFlat SqZeroCountableRing FaithfullyFlatCosk0Alg ∧ ¬
  Surjective (@algebraMap SqZeroCountableRing FaithfullyFlatCosk0Alg _
    (inferInstance : CommRing FaithfullyFlatCosk0Alg).toSemiring _) ∧ (cosk0 SqZeroCountableRing
  FaithfullyFlatCosk0Alg).d0 ≠ (cosk0 SqZeroCountableRing FaithfullyFlatCosk0Alg).d1 := by sorry
theorem finiteDimensional_effectiveDescent_iff {k : Type u} [Field k] (B : TruncCosimplicialAlg k)
  [Finite k (B.obj 0)] : EffectiveDescent B ↔ Finite k (B.obj 1) ∧ ker (diffMap B) = range
  (linearMap k (B.obj 0)) ∧ finrank k (B.obj 1) + 1 = 2 * finrank k (B.obj 0) := by sorry
theorem finiteDimensional_effectiveDescent_iff_pureExactDifference {k : Type u} [Field k] (B :
  TruncCosimplicialAlg k) [Finite k (B.obj 0)] : EffectiveDescent B ↔ PureExactDifference B := by
  sorry
theorem finiteDimensional_effectiveDescent_exists_rational_maximal {k : Type u} [Field k] (B :
  TruncCosimplicialAlg k) [Finite k (B.obj 0)] (h : EffectiveDescent B) : ∃ 𝔪 : Ideal (B.obj 0),
  𝔪.IsMaximal ∧ Bijective (algebraMap k (B.obj 0 ⧸ 𝔪)) := by sorry
theorem finiteDimensional_local_effectiveDescent_residue_and_local {k : Type u} [Field k] (B :
  TruncCosimplicialAlg k) [Finite k (B.obj 0)] [IsLocalRing (B.obj 0)] (h : EffectiveDescent B) :
  Bijective (algebraMap k (B.obj 0 ⧸ IsLocalRing.maximalIdeal (B.obj 0))) ∧ IsLocalRing (B.obj 1) :=
  by sorry
@[ext] structure DividedPowerPoly (A : Type u) [CommRing A] where
  coeff : ℕ →₀ A
noncomputable def DividedPowerPoly.dpMul {A : Type u} [CommRing A] (f g : DividedPowerPoly A) :
  DividedPowerPoly A := ⟨f.coeff.sum fun m a => g.coeff.sum fun n b => single (m + n) ((m +
  n).choose m • (a * b))⟩
theorem DividedPowerPoly.dpMul_comm {A : Type u} [CommRing A] (f g : DividedPowerPoly A) : f.dpMul g
  = g.dpMul f := by sorry
theorem DividedPowerPoly.one_dpMul {A : Type u} [CommRing A] (f : DividedPowerPoly A) : dpMul
  ⟨single 0 1⟩ f = f := by sorry
theorem DividedPowerPoly.zero_dpMul {A : Type u} [CommRing A] (f : DividedPowerPoly A) : dpMul ⟨0⟩ f
  = ⟨0⟩ := by sorry
theorem DividedPowerPoly.dpMul_add {A : Type u} [CommRing A] (f g h : DividedPowerPoly A) : f.dpMul
  ⟨g.coeff + h.coeff⟩ = ⟨(f.dpMul g).coeff + (f.dpMul h).coeff⟩ := by sorry
theorem DividedPowerPoly.dpMul_assoc {A : Type u} [CommRing A] (f g h : DividedPowerPoly A) :
  (f.dpMul g).dpMul h = f.dpMul (g.dpMul h) := by sorry
theorem DividedPowerPoly.zsmul_succ_eq {A : Type u} [CommRing A] (n : ℕ) (f : DividedPowerPoly A) :
  (⟨((n.succ : ℤ)) • f.coeff⟩ : DividedPowerPoly A) = ⟨(n : ℤ) • f.coeff + f.coeff⟩ := by sorry
theorem DividedPowerPoly.zsmul_neg_eq {A : Type u} [CommRing A] (n : ℕ) (f : DividedPowerPoly A) :
  (⟨(Int.negSucc n) • f.coeff⟩ : DividedPowerPoly A) = ⟨-(((n.succ : ℤ)) • f.coeff)⟩ := by sorry
theorem DividedPowerPoly.natCast_succ_eq {A : Type u} [CommRing A] (n : ℕ) : (⟨single 0 ((n + 1 : ℕ)
  : A)⟩ : DividedPowerPoly A) = ⟨single 0 (n : A) + single 0 1⟩ := by sorry
theorem DividedPowerPoly.intCast_negSucc_eq {A : Type u} [CommRing A] (n : ℕ) : (⟨single 0
  ((Int.negSucc n : ℤ) : A)⟩ : DividedPowerPoly A) = ⟨-single 0 (((n + 1 : ℕ) : A))⟩ := by sorry
noncomputable instance instCommRingDividedPowerPoly (A : Type u) [CommRing A] : CommRing
  (DividedPowerPoly A) :=
  { zero := (⟨0⟩), one := (⟨single 0 1⟩), add := (fun f g => ⟨f.coeff + g.coeff⟩), neg := (fun f =>
    ⟨-f.coeff⟩), sub := (fun f g => ⟨f.coeff - g.coeff⟩), nsmul := (fun n f => ⟨n • f.coeff⟩),
    zsmul := (fun z f => ⟨z • f.coeff⟩), mul := (DividedPowerPoly.dpMul), natCast := (fun n =>
    ⟨single 0 (n : A)⟩), intCast := (fun z => ⟨single 0 (z : A)⟩), add_assoc := (fun f g h =>
    DividedPowerPoly.ext (add_assoc f.coeff g.coeff h.coeff)), zero_add := (fun f =>
    DividedPowerPoly.ext (zero_add f.coeff)), add_zero := (fun f => DividedPowerPoly.ext (add_zero
    f.coeff)), add_comm := (fun f g => DividedPowerPoly.ext (add_comm f.coeff g.coeff)),
    sub_eq_add_neg := (fun f g => DividedPowerPoly.ext (sub_eq_add_neg f.coeff g.coeff)),
    neg_add_cancel := (fun f => DividedPowerPoly.ext (neg_add_cancel f.coeff)), nsmul_zero := (fun f
    => DividedPowerPoly.ext (zero_smul ℕ f.coeff)), nsmul_succ := (fun n f => DividedPowerPoly.ext
    (succ_nsmul f.coeff n)), zsmul_zero' := (fun f => DividedPowerPoly.ext (zero_smul ℤ f.coeff)),
    zsmul_succ' := (DividedPowerPoly.zsmul_succ_eq), zsmul_neg' := (DividedPowerPoly.zsmul_neg_eq),
    natCast_zero := (DividedPowerPoly.ext ((congrArg (single 0) (Nat.cast_zero (R := A))).trans
    (Finsupp.single_zero 0))), natCast_succ := (DividedPowerPoly.natCast_succ_eq), intCast_ofNat :=
    (fun n => DividedPowerPoly.ext (congrArg (single 0) (Int.cast_natCast n))), intCast_negSucc :=
    (DividedPowerPoly.intCast_negSucc_eq), mul_assoc := (DividedPowerPoly.dpMul_assoc), one_mul :=
    (DividedPowerPoly.one_dpMul), mul_one := (fun f => (DividedPowerPoly.dpMul_comm f _).trans
    (DividedPowerPoly.one_dpMul f)), zero_mul := (DividedPowerPoly.zero_dpMul), mul_zero := (fun f
    => (DividedPowerPoly.dpMul_comm f _).trans (DividedPowerPoly.zero_dpMul f)), left_distrib :=
    (DividedPowerPoly.dpMul_add), right_distrib := (fun f g h => (DividedPowerPoly.dpMul_comm
    (⟨f.coeff + g.coeff⟩) h).trans ((DividedPowerPoly.dpMul_add h f g).trans (congrArg₂ (fun x y :
    DividedPowerPoly A => (⟨x.coeff + y.coeff⟩ : DividedPowerPoly A)) (DividedPowerPoly.dpMul_comm h
    f) (DividedPowerPoly.dpMul_comm h g)))), mul_comm := (DividedPowerPoly.dpMul_comm) }
theorem DividedPowerPoly.single_zero_mul {A : Type u} [CommRing A] (a b : A) : (⟨single 0 (a * b)⟩ :
  DividedPowerPoly A) = (⟨single 0 a⟩ : DividedPowerPoly A) * ⟨single 0 b⟩ := by sorry
theorem DividedPowerPoly.smul_eq_single_mul {A : Type u} [CommRing A] (a : A) (f : DividedPowerPoly
  A) : (⟨a • f.coeff⟩ : DividedPowerPoly A) = (⟨single 0 a⟩ : DividedPowerPoly A) * f := by sorry
noncomputable instance instAlgebraDividedPowerPoly (A : Type u) [CommRing A] : Algebra A
  (DividedPowerPoly A) :=
  { smul := (fun a f => ⟨a • f.coeff⟩), algebraMap :=
    ({ toFun := (fun a => ⟨single 0 a⟩), map_one' := (rfl),
       map_mul' := (DividedPowerPoly.single_zero_mul),
       map_zero' := (DividedPowerPoly.ext (Finsupp.single_zero 0)),
       map_add' := (fun a b => DividedPowerPoly.ext (single_add 0 a b)) }), commutes' := (fun _ f
     => mul_comm _ f), smul_def' :=
    (DividedPowerPoly.smul_eq_single_mul) }
noncomputable def dpShift (A : Type u) [CommRing A] : DividedPowerPoly A →ₗ[A] DividedPowerPoly A :=
  { toFun := (fun f => ⟨comapDomain Nat.succ f.coeff (Set.injOn_of_injective Nat.succ_injective)⟩),
    map_add' := (fun _ _ => DividedPowerPoly.ext <| Finsupp.ext fun _ => rfl), map_smul' := (fun _ _
    => DividedPowerPoly.ext <| Finsupp.ext fun _ => rfl) }
theorem coeff_dpShift {A : Type u} [CommRing A] (f : DividedPowerPoly A) (k : ℕ) : (dpShift A
  f).coeff k = f.coeff (k + 1) := by sorry
theorem dpShift_mul {A : Type u} [CommRing A] (f g : DividedPowerPoly A) : dpShift A (f * g) = f *
  dpShift A g + dpShift A f * g := by sorry
theorem dpShift_algebraMap {A : Type u} [CommRing A] (a : A) : dpShift A (algebraMap A
  (DividedPowerPoly A) a) = 0 := by sorry
theorem inlAddInrDeriv_map_mul {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (D : R →ₗ[A]
  R) (hleib : ∀ x y : R, D (x * y) = x * D y + D x * y) (x y : R) : (inl (x * y) + inr (D (x * y)) :
  TrivSqZeroExt R R) = (inl x + inr (D x)) * (inl y + inr (D y)) := by sorry
theorem inlAddInrDeriv_map_one {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (D : R →ₗ[A]
  R) (h1 : D 1 = 0) : (inl (1 : R) + inr (D 1) : TrivSqZeroExt R R) = 1 := by sorry
theorem inlAddInrDeriv_map_add {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (D : R →ₗ[A]
  R) (x y : R) : (inl (x + y) + inr (D (x + y)) : TrivSqZeroExt R R) = (inl x + inr (D x)) + (inl y
  + inr (D y)) := by sorry
def derivationTruncAlg {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (D : R →ₗ[A] R) (hleib
  : ∀ x y : R, D (x * y) = x * D y + D x * y) (hcomm : ∀ a : A, D (algebraMap A R a) = 0) :
  TruncCosimplicialAlg A := TruncCosimplicialAlg.ofMaps
  { toFun := (inl), map_one' := (rfl), map_mul' := (fun x y => TrivSqZeroExt.ext rfl ((congrArg₂ (·
    + ·) (mul_zero x) (zero_mul y)).trans (add_zero (0 : R))).symm), map_zero' := (rfl), map_add' :=
    (fun _ _ => TrivSqZeroExt.ext rfl (add_zero (0 : R)).symm), commutes' := (fun _ => rfl) }
  { toFun := (fun r => inl r + inr (D r)), map_one' := (inlAddInrDeriv_map_one D ((congrArg D
    (map_one (algebraMap A R)).symm).trans (hcomm 1))), map_mul' := (inlAddInrDeriv_map_mul D
    hleib), map_zero' := (TrivSqZeroExt.ext (add_zero 0) ((zero_add (D 0)).trans (map_zero D))),
    map_add' := (inlAddInrDeriv_map_add D), commutes' := (fun a => TrivSqZeroExt.ext (add_zero _)
    ((zero_add _).trans (hcomm a))) }
  { toFun := (TrivSqZeroExt.fst), map_one' := (rfl), map_mul' := (fun _ _ => rfl), map_zero' :=
    (rfl), map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) } (AlgHom.ext fun _ => rfl)
  (AlgHom.ext fun r => add_zero r)
noncomputable def dividedPowerDiagAlg (A : Type u) [CommRing A] : TruncCosimplicialAlg A :=
  derivationTruncAlg (dpShift A) dpShift_mul dpShift_algebraMap
theorem dividedPowerDiagAlg_pureExact_not_effectiveDescent (A : Type u) [CommRing A] [Nontrivial A]
  : PureExactDifference (dividedPowerDiagAlg A) ∧ IsIso (descentAdjunction (dividedPowerDiagAlg
  A)).unit ∧ ¬ EffectiveDescent (dividedPowerDiagAlg A) := by sorry
noncomputable def firstOrderJetPolyAlg (A : Type u) [CommRing A] : TruncCosimplicialAlg A :=
  derivationTruncAlg (derivative (R := A)) (fun p q => (Polynomial.derivative_mul (f := p) (g :=
  q)).trans (add_comm (derivative p * q) (p * derivative q))) (fun _ => Polynomial.derivative_C)
theorem firstOrderJetPolyQuot_nonempty_algEquiv (A : Type u) [CommRing A] : Nonempty (((Polynomial A
  ⊗[A] Polynomial A) ⧸ Ideal.span {((1 : Polynomial A) ⊗ₜ[A] X - X ⊗ₜ[A] (1 : Polynomial A)) ^ 2})
  ≃ₐ[A] (firstOrderJetPolyAlg A).obj 1) := by sorry
theorem firstOrderJetPolyAlg_pureExact_not_effectiveDescent (A : Type u) [CommRing A] [Nontrivial A]
  [Algebra ℚ A] : PureExactDifference (firstOrderJetPolyAlg A) ∧ IsIso (descentAdjunction
  (firstOrderJetPolyAlg A)).unit ∧ ¬ EffectiveDescent (firstOrderJetPolyAlg A) := by sorry
def AugmentedFiberProd {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀] (ρ : B₀ →ₐ[A] A) :
  Subalgebra A (B₀ × B₀) := AlgHom.equalizer (ρ.comp (AlgHom.fst A B₀ B₀)) (ρ.comp (AlgHom.snd A B₀
  B₀))
def augmentedConeAlg {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀] (ρ : B₀ →ₐ[A] A) :
  TruncCosimplicialAlg A := TruncCosimplicialAlg.ofMaps
  { toFun := (fun b => ⟨(b, algebraMap A B₀ (ρ b)), (ρ.commutes (ρ b)).symm⟩), map_one' :=
    (Subtype.ext (Prod.ext rfl ((congrArg (algebraMap A B₀) ρ.map_one).trans (map_one (algebraMap A
    B₀))))), map_mul' := (fun x y => Subtype.ext (Prod.ext rfl ((congrArg (algebraMap A B₀)
    (ρ.map_mul x y)).trans (map_mul (algebraMap A B₀) _ _)))), map_zero' := (Subtype.ext (Prod.ext
    rfl ((congrArg (algebraMap A B₀) ρ.map_zero).trans (map_zero (algebraMap A B₀))))), map_add' :=
    (fun x y => Subtype.ext (Prod.ext rfl ((congrArg (algebraMap A B₀) (ρ.map_add x y)).trans
    (map_add (algebraMap A B₀) _ _)))), commutes' := (fun a => Subtype.ext (Prod.ext rfl (congrArg
    (algebraMap A B₀) (ρ.commutes a)))) }
  { toFun := (fun b => ⟨(b, b), rfl⟩), map_one' := (rfl), map_mul' := (fun _ _ => rfl), map_zero' :=
    (rfl), map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) } ((AlgHom.fst A B₀ B₀).comp
  (AugmentedFiberProd ρ).val) (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
theorem augmentedConeAlg_effectiveDescent {A B₀ : Type u} [CommRing A] [CommRing B₀] [Algebra A B₀]
  (ρ : B₀ →ₐ[A] A) : EffectiveDescent (augmentedConeAlg ρ) := by sorry
noncomputable def polynomialConeAlg (A : Type u) [CommRing A] : TruncCosimplicialAlg A :=
  augmentedConeAlg (aeval (0 : A))
theorem polynomialConeAlg_effectiveDescent (A : Type u) [CommRing A] [Nontrivial A] :
  EffectiveDescent (polynomialConeAlg A) ∧ ¬ Surjective (algebraMap A ((polynomialConeAlg A).obj 0))
  ∧ (polynomialConeAlg A).d0 ≠ (polynomialConeAlg A).d1 := by sorry
def trivSqZeroConeAlg (A N : Type u) [CommRing A] [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsCentralScalar A N] : TruncCosimplicialAlg A := augmentedConeAlg (TrivSqZeroExt.fstHom A A N)
theorem trivSqZeroConeAlg_effectiveDescent (A N : Type u) [CommRing A] [AddCommGroup N] [Module A N]
  [Module Aᵐᵒᵖ N] [IsCentralScalar A N] : EffectiveDescent (trivSqZeroConeAlg A N) ∧ (Nontrivial N →
  ¬ Surjective (algebraMap A ((trivSqZeroConeAlg A N).obj 0)) ∧ (trivSqZeroConeAlg A N).d0 ≠
  (trivSqZeroConeAlg A N).d1) := by sorry
def productPairConeAlg (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] : TruncCosimplicialAlg
  A := augmentedConeAlg (AlgHom.fst A A C)
theorem productPairCone_effectiveDescent (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]
  [Nontrivial C] : EffectiveDescent (productPairConeAlg A C) ∧ ¬ Surjective (algebraMap A
  ((productPairConeAlg A C).obj 0)) ∧ (productPairConeAlg A C).d0 ≠ (productPairConeAlg A C).d1 :=
  by sorry
def digraphAlg (A : Type u) [CommRing A] {V : Type u} (E : Set (V × V)) : TruncCosimplicialAlg A :=
  TruncCosimplicialAlg.ofMaps
  { toFun := (fun f => (f, fun e => f e.1.1)), map_one' := (rfl), map_mul' := (fun _ _ => rfl),
    map_zero' := (rfl), map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) }
  { toFun := (fun f => (f, fun e => f e.1.2)), map_one' := (rfl), map_mul' := (fun _ _ => rfl),
    map_zero' := (rfl), map_add' := (fun _ _ => rfl), commutes' := (fun _ => rfl) } (AlgHom.fst A (V
  → A) (E → A)) (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
def IsOrientedSpanningTree {V : Type u} (E : Set (V × V)) : Prop := (∀ e ∈ E, e.1 ≠ e.2) ∧ (∀ e ∈ E,
  (e.2, e.1) ∉ E) ∧ (∀ u v : V, ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) u v) ∧ Set.ncard E
  + 1 = Nat.card V
theorem digraphAlg_effectiveDescent_iff_isOrientedSpanningTree (A : Type u) [CommRing A] [Nontrivial
  A] {V : Type u} [Finite V] [Nonempty V] (E : Set (V × V)) : EffectiveDescent (digraphAlg A E) ↔
  IsOrientedSpanningTree E := by sorry
end Mathoverflow239843
end
