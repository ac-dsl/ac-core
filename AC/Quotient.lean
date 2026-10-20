/-
# §3 The quotient: a symmetric monoidal category in Mathlib's sense

A symmetric monoidal category enriched in setoids `𝒞` becomes an ordinary one, `𝒞.Q`, by taking
equivalence classes of morphisms. Every law that held up to `≈` now holds on the nose, so `𝒞.Q` is
a Mathlib `SymmetricCategory`, and Mathlib's coherence machinery (`monoidal`, `simp`) applies.

The split is deliberate. Below `Sys C`, things are computed: a resource is run, a simulation is a
state map, and representatives matter. From `Sys C` up, only equations between systems matter —
coPara, its 2-cells, security as a 2-cell — and there the quotient is the simpler setting.
-/
import AC.SetoidSMC
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w w'

namespace AC

open CategoryTheory MonoidalCategory

namespace SetoidSMC

variable {Obj : Type w} (𝒞 : SetoidSMC.{w, w'} Obj)

/-- The objects of the quotient: those of `𝒞`, wrapped so that they carry the new structure. -/
structure Q (𝒞 : SetoidSMC.{w, w'} Obj) where
  of ::
  /-- The underlying object. -/
  as : Obj

namespace Q

variable {𝒞}

/-- The class of a morphism. -/
def mk {X Y : Obj} (f : 𝒞.Hom X Y) : Quotient (𝒞.setoid X Y) := Quotient.mk _ f

theorem mk_eq_mk {X Y : Obj} {f g : 𝒞.Hom X Y} : mk f = mk g ↔ 𝒞.Eqv f g :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem sound {X Y : Obj} {f g : 𝒞.Hom X Y} (h : 𝒞.Eqv f g) : mk f = mk g := Quotient.sound h

/-- **The quotient category**: morphisms are classes of morphisms of `𝒞`. -/
instance : Category.{w'} (Q 𝒞) where
  Hom X Y := Quotient (𝒞.setoid X.as Y.as)
  id X := mk (𝒞.id X.as)
  comp f g := Quotient.lift₂ (fun f g => mk (𝒞.comp f g))
    (fun _ _ _ _ h h' => sound (𝒞.comp_congr h h')) f g
  id_comp f := Quotient.inductionOn f fun f => sound (𝒞.id_comp f)
  comp_id f := Quotient.inductionOn f fun f => sound (𝒞.comp_id f)
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h => sound (𝒞.assoc f g h)

/-- A morphism of `𝒞` as a morphism of the quotient. -/
def hom {X Y : Obj} (f : 𝒞.Hom X Y) : Q.of (𝒞 := 𝒞) X ⟶ Q.of Y := mk f

theorem hom_eq_hom {X Y : Obj} {f g : 𝒞.Hom X Y} : hom f = hom g ↔ 𝒞.Eqv f g := mk_eq_mk

theorem hom_surjective {X Y : Q 𝒞} (f : X ⟶ Y) : ∃ g : 𝒞.Hom X.as Y.as, hom g = f :=
  Quotient.exists_rep f

@[simp] theorem hom_id (X : Obj) : hom (𝒞.id X) = 𝟙 (Q.of X) := rfl

@[simp] theorem hom_comp {X Y Z : Obj} (f : 𝒞.Hom X Y) (g : 𝒞.Hom Y Z) :
    hom (𝒞.comp f g) = hom f ≫ hom g := rfl

/-- An isomorphism of `𝒞` as an isomorphism of the quotient. -/
def iso {X Y : Obj} (i : 𝒞.Iso X Y) : Q.of (𝒞 := 𝒞) X ≅ Q.of Y where
  hom := hom i.hom
  inv := hom i.inv
  hom_inv_id := sound i.hom_inv_id
  inv_hom_id := sound i.inv_hom_id

@[reducible] instance : MonoidalCategoryStruct (Q 𝒞) where
  tensorObj X Y := ⟨𝒞.tensorObj X.as Y.as⟩
  whiskerLeft X _ _ g := Quotient.lift (fun g => mk (𝒞.whiskerLeft X.as g))
    (fun _ _ h => sound (𝒞.whiskerLeft_congr _ h)) g
  whiskerRight f Y := Quotient.lift (fun f => mk (𝒞.whiskerRight f Y.as))
    (fun _ _ h => sound (𝒞.whiskerRight_congr _ h)) f
  tensorHom f g := Quotient.lift₂ (fun f g => mk (𝒞.comp (𝒞.whiskerRight f _) (𝒞.whiskerLeft _ g)))
    (fun _ _ _ _ h h' => sound (𝒞.comp_congr (𝒞.whiskerRight_congr _ h) (𝒞.whiskerLeft_congr _ h')))
    f g
  tensorUnit := ⟨𝒞.tensorUnit⟩
  associator X Y Z := iso (𝒞.associator X.as Y.as Z.as)
  leftUnitor X := iso (𝒞.leftUnitor X.as)
  rightUnitor X := iso (𝒞.rightUnitor X.as)

@[simp] theorem hom_whiskerLeft (X : Obj) {Y Z : Obj} (g : 𝒞.Hom Y Z) :
    hom (𝒞.whiskerLeft X g) = Q.of X ◁ hom g := rfl

@[simp] theorem hom_whiskerRight {X X' : Obj} (f : 𝒞.Hom X X') (Y : Obj) :
    hom (𝒞.whiskerRight f Y) = hom f ▷ Q.of Y := rfl

theorem tensorHom_def' {X₁ Y₁ X₂ Y₂ : Q 𝒞} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = f ▷ X₂ ≫ Y₁ ◁ g :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

theorem whiskerLeft_comp' (X : Q 𝒞) {Y Z Z' : Q 𝒞} (g : Y ⟶ Z) (g' : Z ⟶ Z') :
    X ◁ (g ≫ g') = X ◁ g ≫ X ◁ g' :=
  Quotient.inductionOn₂ g g' fun g g' => sound (𝒞.whiskerLeft_comp X.as g g')

theorem comp_whiskerRight' {X X' X'' : Q 𝒞} (f : X ⟶ X') (f' : X' ⟶ X'') (Y : Q 𝒞) :
    (f ≫ f') ▷ Y = f ▷ Y ≫ f' ▷ Y :=
  Quotient.inductionOn₂ f f' fun f f' => sound (𝒞.comp_whiskerRight f f' Y.as)

theorem whisker_exchange' {X X' Y Y' : Q 𝒞} (f : X ⟶ X') (g : Y ⟶ Y') :
    X ◁ g ≫ f ▷ Y' = f ▷ Y ≫ X' ◁ g :=
  Quotient.inductionOn₂ f g fun f g => sound (𝒞.whisker_exchange f g)

theorem whiskerLeft_id' (X Y : Q 𝒞) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := sound (𝒞.whiskerLeft_id X.as Y.as)

theorem id_whiskerRight' (X Y : Q 𝒞) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := sound (𝒞.id_whiskerRight X.as Y.as)

@[reassoc] theorem associator_naturality_left' {X X' : Q 𝒞} (f : X ⟶ X') (Y Z : Q 𝒞) :
    (f ▷ Y) ▷ Z ≫ (α_ X' Y Z).hom = (α_ X Y Z).hom ≫ f ▷ (Y ⊗ Z) :=
  Quotient.inductionOn f fun f => sound (𝒞.associator_naturality_left f Y.as Z.as)

@[reassoc] theorem associator_naturality_middle' (X : Q 𝒞) {Y Y' : Q 𝒞} (f : Y ⟶ Y') (Z : Q 𝒞) :
    (X ◁ f) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ (f ▷ Z) :=
  Quotient.inductionOn f fun f => sound (𝒞.associator_naturality_middle X.as f Z.as)

@[reassoc] theorem associator_naturality_right' (X Y : Q 𝒞) {Z Z' : Q 𝒞} (f : Z ⟶ Z') :
    (X ⊗ Y) ◁ f ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ (Y ◁ f) :=
  Quotient.inductionOn f fun f => sound (𝒞.associator_naturality_right X.as Y.as f)

/-- **The quotient of a setoid-enriched SMC is a monoidal category.** -/
@[reducible] instance : MonoidalCategory (Q 𝒞) where
  tensorHom_def := tensorHom_def'
  id_tensorHom_id X₁ X₂ := by
    rw [tensorHom_def', id_whiskerRight', whiskerLeft_id', Category.comp_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_def', Category.assoc, comp_whiskerRight', whiskerLeft_comp']
    rw [← Category.assoc (_ ◁ f₂), whisker_exchange']
    simp only [Category.assoc]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_def', comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [associator_naturality_right', associator_naturality_middle'_assoc,
      associator_naturality_left'_assoc]
  leftUnitor_naturality f := Quotient.inductionOn f fun f => sound (𝒞.leftUnitor_naturality f)
  rightUnitor_naturality f := Quotient.inductionOn f fun f => sound (𝒞.rightUnitor_naturality f)
  pentagon W X Y Z := sound (𝒞.pentagon W.as X.as Y.as Z.as)
  triangle X Y := sound (𝒞.triangle X.as Y.as)

/-- **The quotient of a setoid-enriched SMC is a symmetric monoidal category.** -/
instance : SymmetricCategory (Q 𝒞) where
  braiding X Y := iso (𝒞.braiding X.as Y.as)
  braiding_naturality_right X _ _ f :=
    Quotient.inductionOn f fun f => sound (𝒞.braiding_naturality_right X.as f)
  braiding_naturality_left f Y :=
    Quotient.inductionOn f fun f => sound (𝒞.braiding_naturality_left f Y.as)
  hexagon_forward X Y Z := sound (𝒞.hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z := sound (𝒞.hexagon_reverse X.as Y.as Z.as)
  symmetry X Y := sound (𝒞.symmetry X.as Y.as)

end Q

end SetoidSMC

end AC
