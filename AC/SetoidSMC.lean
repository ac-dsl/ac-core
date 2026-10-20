/-
# Symmetric monoidal categories enriched in setoids

A **setoid-enriched category** has hom-types carrying an equivalence relation `≈`; composition
respects it, and the category laws hold up to it. A **setoid-enriched symmetric monoidal category**
adds a tensor given by whiskering, and structural isomorphisms, with every law of a symmetric
monoidal category holding up to `≈`.

This is the standard constructive presentation of "a category whose equality of morphisms is a
chosen equivalence". It is what lets the system category of `AC/Sys.lean` be stated on raw data:
morphisms are converters themselves, never equivalence classes of them. The fields mirror Mathlib's
`MonoidalCategory` and `SymmetricCategory` in their whiskered form.
-/
import Mathlib.Order.Defs.Unbundled

universe w w'

namespace AC

/-- A **category enriched in setoids**. -/
structure SetoidCat (Obj : Type w) where
  /-- The morphisms. -/
  Hom : Obj → Obj → Type w'
  /-- When two morphisms are equal. -/
  setoid : ∀ X Y, Setoid (Hom X Y)
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  comp_congr : ∀ {X Y Z} {f f' : Hom X Y} {g g' : Hom Y Z},
    (setoid X Y).r f f' → (setoid Y Z).r g g' → (setoid X Z).r (comp f g) (comp f' g')
  id_comp : ∀ {X Y} (f : Hom X Y), (setoid X Y).r (comp (id X) f) f
  comp_id : ∀ {X Y} (f : Hom X Y), (setoid X Y).r (comp f (id Y)) f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    (setoid W Z).r (comp (comp f g) h) (comp f (comp g h))

namespace SetoidCat

variable {Obj : Type w} (𝒞 : SetoidCat.{w, w'} Obj)

/-- Equality of morphisms. -/
def Eqv {X Y : Obj} (f g : 𝒞.Hom X Y) : Prop := (𝒞.setoid X Y).r f g

/-- An **isomorphism**: inverse morphisms, up to `≈`. -/
structure Iso (X Y : Obj) where
  hom : 𝒞.Hom X Y
  inv : 𝒞.Hom Y X
  hom_inv_id : 𝒞.Eqv (𝒞.comp hom inv) (𝒞.id X)
  inv_hom_id : 𝒞.Eqv (𝒞.comp inv hom) (𝒞.id Y)

end SetoidCat

/-! ## Reasoning up to `≈` in a setoid-enriched category -/

namespace SetoidCat

variable {Obj : Type w} (𝒞 : SetoidCat.{w, w'} Obj) {W X Y Z : Obj}

theorem Eqv.refl (f : 𝒞.Hom X Y) : 𝒞.Eqv f f := (𝒞.setoid X Y).iseqv.refl f

variable {𝒞}

theorem Eqv.symm {f g : 𝒞.Hom X Y} (h : 𝒞.Eqv f g) : 𝒞.Eqv g f := (𝒞.setoid X Y).iseqv.symm h

theorem Eqv.trans {f g h : 𝒞.Hom X Y} (h₁ : 𝒞.Eqv f g) (h₂ : 𝒞.Eqv g h) : 𝒞.Eqv f h :=
  (𝒞.setoid X Y).iseqv.trans h₁ h₂

instance : Trans (𝒞.Eqv (X := X) (Y := Y)) (𝒞.Eqv (X := X) (Y := Y)) (𝒞.Eqv (X := X) (Y := Y)) :=
  ⟨Eqv.trans⟩

theorem Eqv.comp_left {f f' : 𝒞.Hom X Y} (h : 𝒞.Eqv f f') (g : 𝒞.Hom Y Z) :
    𝒞.Eqv (𝒞.comp f g) (𝒞.comp f' g) := 𝒞.comp_congr h (Eqv.refl 𝒞 g)

theorem Eqv.comp_right (f : 𝒞.Hom X Y) {g g' : 𝒞.Hom Y Z} (h : 𝒞.Eqv g g') :
    𝒞.Eqv (𝒞.comp f g) (𝒞.comp f g') := 𝒞.comp_congr (Eqv.refl 𝒞 f) h

/-- Reassociate `(f ; g) ; h` and use `g ; h ≈ k`. -/
theorem Eqv.assoc_right {f : 𝒞.Hom W X} {g : 𝒞.Hom X Y} {h : 𝒞.Hom Y Z} {k : 𝒞.Hom X Z}
    (e : 𝒞.Eqv (𝒞.comp g h) k) : 𝒞.Eqv (𝒞.comp (𝒞.comp f g) h) (𝒞.comp f k) :=
  Eqv.trans (𝒞.assoc f g h) (Eqv.comp_right f e)

/-- Reassociate `f ; (g ; h)` and use `f ; g ≈ k`. -/
theorem Eqv.assoc_left {f : 𝒞.Hom W X} {g : 𝒞.Hom X Y} {h : 𝒞.Hom Y Z} {k : 𝒞.Hom W Y}
    (e : 𝒞.Eqv (𝒞.comp f g) k) : 𝒞.Eqv (𝒞.comp f (𝒞.comp g h)) (𝒞.comp k h) :=
  Eqv.trans (Eqv.symm (𝒞.assoc f g h)) (Eqv.comp_left e h)

end SetoidCat

/-- A **symmetric monoidal category enriched in setoids**, in whiskered form. -/
structure SetoidSMC (Obj : Type w) extends SetoidCat.{w, w'} Obj where
  tensorObj : Obj → Obj → Obj
  tensorUnit : Obj
  /-- `X ◁ g`. -/
  whiskerLeft : ∀ (X : Obj) {Y Z : Obj}, Hom Y Z → Hom (tensorObj X Y) (tensorObj X Z)
  /-- `f ▷ Y`. -/
  whiskerRight : ∀ {X X' : Obj}, Hom X X' → ∀ (Y : Obj), Hom (tensorObj X Y) (tensorObj X' Y)
  whiskerLeft_congr : ∀ (X : Obj) {Y Z : Obj} {g g' : Hom Y Z},
    toSetoidCat.Eqv g g' → toSetoidCat.Eqv (whiskerLeft X g) (whiskerLeft X g')
  whiskerRight_congr : ∀ {X X' : Obj} {f f' : Hom X X'} (Y : Obj),
    toSetoidCat.Eqv f f' → toSetoidCat.Eqv (whiskerRight f Y) (whiskerRight f' Y)
  whiskerLeft_id : ∀ (X Y : Obj), toSetoidCat.Eqv (whiskerLeft X (id Y)) (id (tensorObj X Y))
  id_whiskerRight : ∀ (X Y : Obj), toSetoidCat.Eqv (whiskerRight (id X) Y) (id (tensorObj X Y))
  whiskerLeft_comp : ∀ (X : Obj) {Y Z Z' : Obj} (g : Hom Y Z) (g' : Hom Z Z'),
    toSetoidCat.Eqv (whiskerLeft X (comp g g')) (comp (whiskerLeft X g) (whiskerLeft X g'))
  comp_whiskerRight : ∀ {X X' X'' : Obj} (f : Hom X X') (f' : Hom X' X'') (Y : Obj),
    toSetoidCat.Eqv (whiskerRight (comp f f') Y) (comp (whiskerRight f Y) (whiskerRight f' Y))
  /-- Morphisms on disjoint factors commute. -/
  whisker_exchange : ∀ {X X' Y Y' : Obj} (f : Hom X X') (g : Hom Y Y'),
    toSetoidCat.Eqv (comp (whiskerLeft X g) (whiskerRight f Y'))
      (comp (whiskerRight f Y) (whiskerLeft X' g))
  associator : ∀ X Y Z : Obj,
    toSetoidCat.Iso (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  leftUnitor : ∀ X : Obj, toSetoidCat.Iso (tensorObj tensorUnit X) X
  rightUnitor : ∀ X : Obj, toSetoidCat.Iso (tensorObj X tensorUnit) X
  associator_naturality_left : ∀ {X X' : Obj} (f : Hom X X') (Y Z : Obj),
    toSetoidCat.Eqv (comp (whiskerRight (whiskerRight f Y) Z) (associator X' Y Z).hom)
      (comp (associator X Y Z).hom (whiskerRight f (tensorObj Y Z)))
  associator_naturality_middle : ∀ (X : Obj) {Y Y' : Obj} (f : Hom Y Y') (Z : Obj),
    toSetoidCat.Eqv (comp (whiskerRight (whiskerLeft X f) Z) (associator X Y' Z).hom)
      (comp (associator X Y Z).hom (whiskerLeft X (whiskerRight f Z)))
  associator_naturality_right : ∀ (X Y : Obj) {Z Z' : Obj} (f : Hom Z Z'),
    toSetoidCat.Eqv (comp (whiskerLeft (tensorObj X Y) f) (associator X Y Z').hom)
      (comp (associator X Y Z).hom (whiskerLeft X (whiskerLeft Y f)))
  leftUnitor_naturality : ∀ {X Y : Obj} (f : Hom X Y),
    toSetoidCat.Eqv (comp (whiskerLeft tensorUnit f) (leftUnitor Y).hom)
      (comp (leftUnitor X).hom f)
  rightUnitor_naturality : ∀ {X Y : Obj} (f : Hom X Y),
    toSetoidCat.Eqv (comp (whiskerRight f tensorUnit) (rightUnitor Y).hom)
      (comp (rightUnitor X).hom f)
  pentagon : ∀ W X Y Z : Obj,
    toSetoidCat.Eqv
      (comp (whiskerRight (associator W X Y).hom Z)
        (comp (associator W (tensorObj X Y) Z).hom (whiskerLeft W (associator X Y Z).hom)))
      (comp (associator (tensorObj W X) Y Z).hom (associator W X (tensorObj Y Z)).hom)
  triangle : ∀ X Y : Obj,
    toSetoidCat.Eqv (comp (associator X tensorUnit Y).hom (whiskerLeft X (leftUnitor Y).hom))
      (whiskerRight (rightUnitor X).hom Y)
  braiding : ∀ X Y : Obj, toSetoidCat.Iso (tensorObj X Y) (tensorObj Y X)
  braiding_naturality_left : ∀ {X X' : Obj} (f : Hom X X') (Y : Obj),
    toSetoidCat.Eqv (comp (whiskerRight f Y) (braiding X' Y).hom)
      (comp (braiding X Y).hom (whiskerLeft Y f))
  braiding_naturality_right : ∀ (X : Obj) {Y Y' : Obj} (f : Hom Y Y'),
    toSetoidCat.Eqv (comp (whiskerLeft X f) (braiding X Y').hom)
      (comp (braiding X Y).hom (whiskerRight f X))
  hexagon_forward : ∀ X Y Z : Obj,
    toSetoidCat.Eqv
      (comp (associator X Y Z).hom
        (comp (braiding X (tensorObj Y Z)).hom (associator Y Z X).hom))
      (comp (whiskerRight (braiding X Y).hom Z)
        (comp (associator Y X Z).hom (whiskerLeft Y (braiding X Z).hom)))
  hexagon_reverse : ∀ X Y Z : Obj,
    toSetoidCat.Eqv
      (comp (associator X Y Z).inv
        (comp (braiding (tensorObj X Y) Z).hom (associator Z X Y).inv))
      (comp (whiskerLeft X (braiding Y Z).hom)
        (comp (associator X Z Y).inv (whiskerRight (braiding X Z).hom Y)))
  symmetry : ∀ X Y : Obj,
    toSetoidCat.Eqv (comp (braiding X Y).hom (braiding Y X).hom) (id (tensorObj X Y))

end AC
