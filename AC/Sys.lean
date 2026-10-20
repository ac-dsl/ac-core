/-
# §3 The system category `Sys C`

**Theorem.** Interfaces and converters form a symmetric monoidal category enriched in setoids
(`Sys C : SetoidSMC (Interface C)`):

| | |
|---|---|
| objects | interfaces |
| morphisms `P ⟶ Q` | converters with inside `P`, outside `Q` (raw, never quotiented) |
| equality of morphisms | contextual equivalence `≈` |
| composition, identity | stacking, the relay of every port |
| tensor | `⊕` on interfaces; `f ▷ X = f.parL X`, `X ◁ g = parR X g` |
| unit | `∅` |
| associator, unitors, braiding | relays of the evident port relabellings |

A resource is a morphism out of `∅`, a distinguisher a morphism into `𝕍`.

## How the laws are proved

The laws that mention one converter `f` and structure around it (naturality, congruence of
whiskering) are proved by **conjugation**: whiskered `f`, attached to a resource, is `f` whiskered by a
different interface, attached to a relabelled resource and relabelled back (`equiv_of_conj`). The
laws between structural maps only (pentagon, hexagons, …) are laws between relays, which compose as
their relabellings do. The remaining one (interchange) is the simulation `commuteHom` of
`AC/System/Par.lean`. The lemmas are in `AC/Sys/Lemmas.lean`.
-/
import AC.Sys.Lemmas

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P Q : Interface C}

section closed

variable [SymmetricCategory C] [Model C]

variable (C) in
/-- Interfaces and converters, up to contextual equivalence: a category enriched in setoids. -/
@[reducible] def SysCat : SetoidCat (Interface C) where
  Hom := Converter
  setoid := Converter.setoid
  id := Converter.id
  comp := Converter.comp
  comp_congr := Converter.Equiv.comp
  id_comp f := (Converter.idCompHom f).equiv
  comp_id f := (Converter.compIdHom f).equiv
  assoc f g h := (Converter.assocHom f g h).equiv

/-- A structural isomorphism: the relays of two relabellings that undo each other. -/
def relayIso (m : Relabel P Q) (m' : Relabel Q P) (h₁ : ∀ j, m.f (m'.f j) = j)
    (h₂ : ∀ j, m'.f (m.f j) = j) : (SysCat C).Iso P Q where
  hom := Converter.relay m
  inv := Converter.relay m'
  hom_inv_id := relay_inverse h₁
  inv_hom_id := relay_inverse h₂

/-! ## The theorem -/

variable (C) in
/-- **`Sys C` is a symmetric monoidal category enriched in setoids** (§3). Objects are interfaces;
morphisms are converters, raw; equality is contextual equivalence; the tensor is `⊕`, the unit `∅`;
the structural isomorphisms are relays. -/
@[reducible] def Sys : SetoidSMC (Interface C) where
  toSetoidCat := SysCat C
  tensorObj := Interface.sum
  tensorUnit := Interface.empty
  whiskerLeft X _ _ g := Converter.parR X g
  whiskerRight f Y := f.parL Y
  whiskerLeft_congr X _ _ _ _ h := Converter.Equiv.parR X h
  whiskerRight_congr Y h := Converter.Equiv.parL h Y
  whiskerLeft_id X Y := (parRIdHom X Y).equiv
  id_whiskerRight X Y := (parLIdHom X Y).equiv
  whiskerLeft_comp X _ _ _ g g' := (parRCompHom g g' X).equiv
  comp_whiskerRight f f' Y := (parLCompHom f f' Y).equiv
  whisker_exchange f g := (commuteHom f g).equiv.symm
  associator X Y Z := relayIso (Relabel.assoc X Y Z) (Relabel.assocInv X Y Z)
    (by rintro ((x | y) | z) <;> rfl) (by rintro (x | (y | z)) <;> rfl)
  leftUnitor X := relayIso (Relabel.leftUnitor X) (Relabel.leftUnitorInv X)
    (by rintro (e | x); exacts [e.elim, rfl]) (fun _ => rfl)
  rightUnitor X := relayIso (Relabel.rightUnitor X) (Relabel.rightUnitorInv X)
    (by rintro (x | e); exacts [rfl, e.elim]) (fun _ => rfl)
  associator_naturality_left f Y Z := natural_of (natAssocLeft f Y Z)
  associator_naturality_middle X _ _ f Z := natural_of (natAssocMiddle X f Z)
  associator_naturality_right X Y _ _ f := natural_of (natAssocRight X Y f)
  leftUnitor_naturality f := natural_of (natLeftUnitor f)
  rightUnitor_naturality f := natural_of (natRightUnitor f)
  pentagon W X Y Z :=
    calc _ ≈ (Converter.relay ((Relabel.assoc W X Y).sum (Relabel.id Z))).comp
            ((Converter.relay (Relabel.assoc W (X ⊕ᵢ Y) Z)).comp
              (Converter.relay ((Relabel.id W).sum (Relabel.assoc X Y Z)))) :=
          Converter.Equiv.comp (relayParLHom _ _).equiv
            (Converter.Equiv.comp_right _ (relayParRHom _ _).equiv)
      _ ≈ _ := relay_comp3 _ _ _
      _ ≈ Converter.relay ((Relabel.assoc (W ⊕ᵢ X) Y Z).comp (Relabel.assoc W X (Y ⊕ᵢ Z))) :=
          relay_congr (by rintro (w | (x | (y | z))) <;> rfl)
      _ ≈ _ := (relay_comp_equiv _ _).symm
  triangle X Y :=
    calc _ ≈ (Converter.relay (Relabel.assoc X Interface.empty Y)).comp
            (Converter.relay ((Relabel.id X).sum (Relabel.leftUnitor Y))) :=
          Converter.Equiv.comp_right _ (relayParRHom _ _).equiv
      _ ≈ _ := relay_comp_equiv _ _
      _ ≈ Converter.relay ((Relabel.rightUnitor X).sum (Relabel.id Y)) :=
          relay_congr (by rintro (x | y) <;> rfl)
      _ ≈ _ := (relayParLHom _ _).equiv.symm
  braiding X Y := relayIso (Relabel.braid X Y) (Relabel.braid Y X)
    (by rintro (x | y) <;> rfl) (by rintro (y | x) <;> rfl)
  braiding_naturality_left f Y := natural_of (natBraidLeft f Y)
  braiding_naturality_right X _ _ f := natural_of (natBraidRight X f)
  hexagon_forward X Y Z :=
    calc _ ≈ _ := relay_comp3 _ _ _
      _ ≈ Converter.relay (((Relabel.braid X Y).sum (Relabel.id Z)).comp
            ((Relabel.assoc Y X Z).comp ((Relabel.id Y).sum (Relabel.braid X Z)))) :=
          relay_congr (by rintro (y | (z | x)) <;> rfl)
      _ ≈ _ := (relay_comp3 _ _ _).symm
      _ ≈ _ := (Converter.Equiv.comp (relayParLHom _ _).equiv
            (Converter.Equiv.comp_right _ (relayParRHom _ _).equiv)).symm
  hexagon_reverse X Y Z :=
    calc _ ≈ _ := relay_comp3 _ _ _
      _ ≈ Converter.relay (((Relabel.id X).sum (Relabel.braid Y Z)).comp
            ((Relabel.assocInv X Z Y).comp ((Relabel.braid X Z).sum (Relabel.id Y)))) :=
          relay_congr (by rintro ((z | x) | y) <;> rfl)
      _ ≈ _ := (relay_comp3 _ _ _).symm
      _ ≈ _ := (Converter.Equiv.comp (relayParRHom _ _).equiv
            (Converter.Equiv.comp_right _ (relayParLHom _ _).equiv)).symm
  symmetry X Y := relay_inverse (by rintro (x | y) <;> rfl)

end closed

end AC
