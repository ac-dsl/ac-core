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
their relabellings do. The remaining ones (interchange) are the state correspondences of
`AC/Par.lean`.
-/
import AC.Equiv
import AC.SetoidSMC

universe v u

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {P P' Q Q' S X Y : Interface C}

/-! ## Restricted resources: a normal form -/

/-- The left injection of a sum, as a relabelling. -/
@[reducible] def Relabel.inl (P P' : Interface C) : Relabel (P ⊕ᵢ P') P :=
  ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩

/-- The right injection of a sum, as a relabelling. -/
@[reducible] def Relabel.inr (P P' : Interface C) : Relabel (P ⊕ᵢ P') P' :=
  ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩

theorem run_restrict_restrict (m : Relabel P Q) (m' : Relabel Q S) (R : Resource P) {A B : C}
    (p : Prog S A B) : run ((R.restrict m).restrict m') p = run (R.restrict (m.comp m')) p := by
  have h := run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso ((R.restrict m).restrict m') (R.restrict (m.comp m'))) p
  simp at h
  exact h.trans (Category.comp_id _)

theorem run_embedL' (R : Resource (P ⊕ᵢ P')) {A B : C} (p : Prog P A B) :
    run R p.embedL = run (R.restrict (Relabel.inl P P')) p := by
  have h := run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso R.restrictL (R.restrict (Relabel.inl P P'))) p
  simp at h
  rw [run_embedL]
  exact h.trans (Category.comp_id _)

theorem run_embedR' (R : Resource (P ⊕ᵢ P')) {A B : C} (p : Prog P' A B) :
    run R p.embedR = run (R.restrict (Relabel.inr P P')) p := by
  have h := run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso R.restrictR (R.restrict (Relabel.inr P P'))) p
  simp at h
  rw [run_embedR]
  exact h.trans (Category.comp_id _)

theorem run_restrict_congr {m m' : Relabel P Q} (h : ∀ j, m.f j = m'.f j) (R : Resource P)
    {A B : C} (p : Prog Q A B) : run (R.restrict m) p = run (R.restrict m') p := by
  obtain rfl : m = m' := Relabel.ext (funext h)
  rfl

theorem run_restrict_id (R : Resource P) {A B : C} (p : Prog P A B) :
    run (R.restrict (Relabel.id P)) p = run R p := by
  rw [run_iso' (⟨_root_.CategoryTheory.Iso.refl _, by simp, fun k => by simp⟩ :
    Resource.Iso (R.restrict (Relabel.id P)) R) p]
  simp only [Iso.refl_hom]
  erw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]

/-! ## Conjugation -/

section closed

variable [SymmetricCategory C] [Model C]

/-- **Conjugation.** If `γ`, whiskered by any `Y` and attached to any resource, is `α` whiskered by
`Z Y`, attached to the relabelled resource and relabelled back — and likewise `γ'` and `α'` — then
`α ≈ α'` gives `γ ≈ γ'`. -/
theorem equiv_of_conj {A B : Interface C} {γ γ' : Converter A B} {α α' : Converter P Q}
    (h : α ≈ α') (Z : Interface C → Interface C) (mi : ∀ Y, Relabel (A ⊕ᵢ Y) (P ⊕ᵢ Z Y))
    (mo : ∀ Y, Relabel (Q ⊕ᵢ Z Y) (B ⊕ᵢ Y))
    (hγ : ∀ Y R, Resource.Iso (attach (γ.parL Y) R)
      ((attach (α.parL (Z Y)) (R.restrict (mi Y))).restrict (mo Y)))
    (hγ' : ∀ Y R, Resource.Iso (attach (γ'.parL Y) R)
      ((attach (α'.parL (Z Y)) (R.restrict (mi Y))).restrict (mo Y))) : γ ≈ γ' := by
  rw [equiv_iff] at h ⊢
  intro Y R D
  have key : ∀ (δ : Converter A B) (β : Converter P Q),
      Resource.Iso (attach (δ.parL Y) R)
        ((attach (β.parL (Z Y)) (R.restrict (mi Y))).restrict (mo Y)) →
      (attach D (attach (δ.parL Y) R)).obs =
        (attach ((Converter.relay (mo Y)).comp D) (attach (β.parL (Z Y)) (R.restrict (mi Y)))).obs :=
    fun δ β hδ =>
      ((hδ.trans (attachRelayIso _ _).symm).under D |>.trans (attachCompIso _ _ _).symm).obs_eq
  rw [key γ α (hγ Y R), key γ' α' (hγ' Y R)]
  exact h (Z Y) _ _

/-! ## Congruence of whiskering -/

/-- `f ▷ X`, whiskered by `Y`, is `f ▷ (X ⊕ Y)` conjugated by the associator. -/
def whiskerRight_conj (f : Converter P Q) (X Y : Interface C) (R : Resource ((P ⊕ᵢ X) ⊕ᵢ Y)) :
    Resource.Iso (attach ((f.parL X).parL Y) R)
      ((attach (f.parL (X ⊕ᵢ Y)) (R.restrict (Relabel.assoc P X Y))).restrict
        (Relabel.assocInv Q X Y)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step := by
    rintro ((q | x) | y)
    · simp [attach, -run_embedL, run_embedL', run_restrict_restrict]
    · simp [attach, run_pass]
    · simp [attach, run_pass]


/-- **`‖` respects `≈` on the left.** -/
theorem Converter.Equiv.parL {f f' : Converter P Q} (h : f ≈ f') (X : Interface C) :
    f.parL X ≈ f'.parL X :=
  equiv_of_conj h (fun Y => X ⊕ᵢ Y) (fun Y => Relabel.assoc P X Y) (fun Y => Relabel.assocInv Q X Y)
    (whiskerRight_conj f X) (whiskerRight_conj f' X)

/-- Moving a left neighbour into the side interface. -/
@[reducible] def Relabel.shiftIn (X P Y : Interface C) : Relabel ((X ⊕ᵢ P) ⊕ᵢ Y) (P ⊕ᵢ (X ⊕ᵢ Y)) where
  f
    | .inl p => .inl (.inr p)
    | .inr (.inl x) => .inl (.inl x)
    | .inr (.inr y) => .inr y
  hIn
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  hOut
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Moving the side interface's first part back to the left. -/
@[reducible] def Relabel.shiftOut (Q X Y : Interface C) : Relabel (Q ⊕ᵢ (X ⊕ᵢ Y)) ((X ⊕ᵢ Q) ⊕ᵢ Y) where
  f
    | .inl (.inl x) => .inr (.inl x)
    | .inl (.inr q) => .inl q
    | .inr y => .inr (.inr y)
  hIn
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  hOut
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl

/-- `X ◁ g`, whiskered by `Y`, is `g ▷ (X ⊕ Y)` conjugated by moving `X` across. -/
def whiskerLeft_conj (X : Interface C) (g : Converter P Q) (Y : Interface C)
    (R : Resource ((X ⊕ᵢ P) ⊕ᵢ Y)) :
    Resource.Iso (attach ((Converter.parR X g).parL Y) R)
      ((attach (g.parL (X ⊕ᵢ Y)) (R.restrict (Relabel.shiftIn X P Y))).restrict
        (Relabel.shiftOut Q X Y)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  step := by
    rintro ((x | q) | y)
    · simp [attach, -run_embedL, run_embedL', run_pass]
    · simp [attach, -run_embedL, -run_embedR, run_embedL', run_embedR', run_restrict_restrict]
    · simp [attach, run_pass]

/-- **`‖` respects `≈` on the right.** -/
theorem Converter.Equiv.parR (X : Interface C) {g g' : Converter P Q} (h : g ≈ g') :
    Converter.parR X g ≈ Converter.parR X g' :=
  equiv_of_conj h (fun Y => X ⊕ᵢ Y) (fun Y => Relabel.shiftIn X P Y) (fun Y => Relabel.shiftOut Q X Y)
    (whiskerLeft_conj X g) (whiskerLeft_conj X g')

end closed

/-! ## Relays compose as relabellings do -/

section braided

variable [BraidedCategory C]

omit [BraidedCategory C] in
theorem run_relabelOut (γ : Converter P Q) (m : Relabel Q S) (R : Resource P) (k : S.Port) :
    run R ((γ.relabelOut m).answer k) =
      ((eqToHom (m.hIn k) ▷ γ.State) ▷ R.State) ≫ run R (γ.answer (m.f k)) ≫
        ((eqToHom (m.hOut k).symm ▷ γ.State) ▷ R.State) := by
  simp [run_comp, run_precomp]

omit [BraidedCategory C] in
theorem run_relabelIn (m : Relabel P Q) (δ : Converter Q S) (R : Resource P) (k : S.Port) :
    run R ((δ.relabelIn m).answer k) = run (R.restrict m) (δ.answer k) := run_rename _ _ _

def relayRelayIso (m : Relabel P Q) (m' : Relabel Q S) :
    Converter.Iso ((Converter.relay m).comp (Converter.relay m')) (Converter.relay (m.comp m')) :=
  (relayCompIso m (Converter.relay m')).trans
    { e := _root_.CategoryTheory.Iso.refl _
      init := by simp
      answer := fun R k => by
        simp only [Converter.relabelIn, Converter.relay, run_rename, run, Resource.restrict_step,
          Resource.restrict_State, Relabel.comp, _root_.CategoryTheory.Iso.refl_hom,
          MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
        rw [← eqToHom_trans (m'.hIn k) (m.hIn (m'.f k)),
          ← eqToHom_trans (m.hOut (m'.f k)).symm (m'.hOut k).symm]
        monoidal }

def relayIdIso (P : Interface C) :
    Converter.Iso (Converter.relay (Relabel.id P)) (Converter.id P) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by simp [run]

def relayParLIso (m : Relabel P Q) (X : Interface C) :
    Converter.Iso ((Converter.relay m).parL X) (Converter.relay (m.sum (Relabel.id X))) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with q | x
    · simp only [Converter.relay, Converter.parL, run_embedL, run, _root_.CategoryTheory.Iso.refl_hom,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      monoidal
    · simp [run_pass, run, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]

def relayParRIso (X : Interface C) (m : Relabel P Q) :
    Converter.Iso (Converter.parR X (Converter.relay m)) (Converter.relay ((Relabel.id X).sum m)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with x | q
    · simp [run_pass, run, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
    · simp only [Converter.relay, Converter.parR, run_embedR, run, _root_.CategoryTheory.Iso.refl_hom,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      monoidal

/-! ### The naturality squares, as correspondences between renamings -/

/-- Compare two renamings of a whiskered converter, port by port. -/
macro "nat_tac" : tactic => `(tactic| (simp [run_comp, run_precomp, run_relabelIn, -run_embedL, -run_embedR,
  run_embedL', run_embedR', run_restrict_restrict, run_pass]))

def natAssocLeft {X X' : Interface C} (f : Converter X X') (Y Z : Interface C) :
    Converter.Iso (((f.parL Y).parL Z).relabelOut (Relabel.assoc X' Y Z))
      ((f.parL (Y ⊕ᵢ Z)).relabelIn (Relabel.assoc X Y Z)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with x | (y | z) <;> nat_tac

def natAssocMiddle (X : Interface C) {Y Y' : Interface C} (f : Converter Y Y') (Z : Interface C) :
    Converter.Iso (((Converter.parR X f).parL Z).relabelOut (Relabel.assoc X Y' Z))
      ((Converter.parR X (f.parL Z)).relabelIn (Relabel.assoc X Y Z)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with x | (y | z) <;> nat_tac

def natAssocRight (X Y : Interface C) {Z Z' : Interface C} (f : Converter Z Z') :
    Converter.Iso ((Converter.parR (X ⊕ᵢ Y) f).relabelOut (Relabel.assoc X Y Z'))
      ((Converter.parR X (Converter.parR Y f)).relabelIn (Relabel.assoc X Y Z)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with x | (y | z) <;> nat_tac

def natLeftUnitor {X Y : Interface C} (f : Converter X Y) :
    Converter.Iso ((Converter.parR Interface.empty f).relabelOut (Relabel.leftUnitor Y))
      (f.relabelIn (Relabel.leftUnitor X)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by nat_tac

def natRightUnitor {X Y : Interface C} (f : Converter X Y) :
    Converter.Iso ((f.parL Interface.empty).relabelOut (Relabel.rightUnitor Y))
      (f.relabelIn (Relabel.rightUnitor X)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by nat_tac

def natBraidLeft {X X' : Interface C} (f : Converter X X') (Y : Interface C) :
    Converter.Iso ((f.parL Y).relabelOut (Relabel.braid X' Y))
      ((Converter.parR Y f).relabelIn (Relabel.braid X Y)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with y | x <;> nat_tac

def natBraidRight (X : Interface C) {Y Y' : Interface C} (f : Converter Y Y') :
    Converter.Iso ((Converter.parR X f).relabelOut (Relabel.braid X Y'))
      ((f.parL X).relabelIn (Relabel.braid X Y)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with y | x <;> nat_tac

end braided

section closed

variable [SymmetricCategory C] [Model C]

theorem relay_congr {m m' : Relabel P Q} (h : ∀ j, m.f j = m'.f j) :
    Converter.relay m ≈ Converter.relay m' := by
  obtain rfl : m = m' := Relabel.ext (funext h)
  exact Converter.Equiv.refl _

theorem relay_comp_equiv (m : Relabel P Q) (m' : Relabel Q S) :
    (Converter.relay m).comp (Converter.relay m') ≈ Converter.relay (m.comp m') :=
  (relayRelayIso m m').equiv

/-- Two relabellings that undo each other give inverse relays. -/
theorem relay_inverse {m : Relabel P Q} {m' : Relabel Q P} (h : ∀ j, m.f (m'.f j) = j) :
    (Converter.relay m).comp (Converter.relay m') ≈ Converter.id P :=
  (relay_comp_equiv m m').trans ((relay_congr h).trans (relayIdIso P).equiv)

/-! ## Naturality -/

/-- To prove a naturality square, compare the two renamings of the converter. -/
theorem natural_of {γ : Converter P Q} {δ : Converter P' S} {m : Relabel Q S} {m' : Relabel P P'}
    (h : Converter.Iso (γ.relabelOut m) (δ.relabelIn m')) :
    γ.comp (Converter.relay m) ≈ (Converter.relay m').comp δ :=
  ((compRelayIso γ m).trans (h.trans (relayCompIso m' δ).symm)).equiv

/-! ## Laws between structural maps -/

theorem relay_comp3 {T : Interface C} (m₁ : Relabel P Q) (m₂ : Relabel Q S) (m₃ : Relabel S T) :
    (Converter.relay m₁).comp ((Converter.relay m₂).comp (Converter.relay m₃)) ≈
      Converter.relay (m₁.comp (m₂.comp m₃)) :=
  (Converter.Equiv.comp_right _ (relay_comp_equiv m₂ m₃)).trans (relay_comp_equiv _ _)

variable (C) in
/-- Interfaces and converters, up to contextual equivalence: a category enriched in setoids. -/
def SysCat : SetoidCat (Interface C) where
  Hom := Converter
  setoid := Converter.setoid
  id := Converter.id
  comp := Converter.comp
  comp_congr := Converter.Equiv.comp
  id_comp f := (Converter.idCompIso f).equiv
  comp_id f := (Converter.compIdIso f).equiv
  assoc f g h := (Converter.assocIso f g h).equiv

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
def Sys : SetoidSMC (Interface C) where
  toSetoidCat := SysCat C
  tensorObj := Interface.sum
  tensorUnit := Interface.empty
  whiskerLeft X _ _ g := Converter.parR X g
  whiskerRight f Y := f.parL Y
  whiskerLeft_congr X _ _ _ _ h := Converter.Equiv.parR X h
  whiskerRight_congr Y h := Converter.Equiv.parL h Y
  whiskerLeft_id X Y := (parRIdIso X Y).equiv
  id_whiskerRight X Y := (parLIdIso X Y).equiv
  whiskerLeft_comp X _ _ _ g g' := (parRCompIso g g' X).equiv
  comp_whiskerRight f f' Y := (parLCompIso f f' Y).equiv
  whisker_exchange f g := (commuteIso f g).symm.equiv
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
          Converter.Equiv.comp (relayParLIso _ _).equiv
            (Converter.Equiv.comp_right _ (relayParRIso _ _).equiv)
      _ ≈ _ := relay_comp3 _ _ _
      _ ≈ Converter.relay ((Relabel.assoc (W ⊕ᵢ X) Y Z).comp (Relabel.assoc W X (Y ⊕ᵢ Z))) :=
          relay_congr (by rintro (w | (x | (y | z))) <;> rfl)
      _ ≈ _ := (relay_comp_equiv _ _).symm
  triangle X Y :=
    calc _ ≈ (Converter.relay (Relabel.assoc X Interface.empty Y)).comp
            (Converter.relay ((Relabel.id X).sum (Relabel.leftUnitor Y))) :=
          Converter.Equiv.comp_right _ (relayParRIso _ _).equiv
      _ ≈ _ := relay_comp_equiv _ _
      _ ≈ Converter.relay ((Relabel.rightUnitor X).sum (Relabel.id Y)) :=
          relay_congr (by rintro (x | y) <;> rfl)
      _ ≈ _ := (relayParLIso _ _).equiv.symm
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
      _ ≈ _ := (Converter.Equiv.comp (relayParLIso _ _).equiv
            (Converter.Equiv.comp_right _ (relayParRIso _ _).equiv)).symm
  hexagon_reverse X Y Z :=
    calc _ ≈ _ := relay_comp3 _ _ _
      _ ≈ Converter.relay (((Relabel.id X).sum (Relabel.braid Y Z)).comp
            ((Relabel.assocInv X Z Y).comp ((Relabel.braid X Z).sum (Relabel.id Y)))) :=
          relay_congr (by rintro ((z | x) | y) <;> rfl)
      _ ≈ _ := (relay_comp3 _ _ _).symm
      _ ≈ _ := (Converter.Equiv.comp (relayParRIso _ _).equiv
            (Converter.Equiv.comp_right _ (relayParLIso _ _).equiv)).symm
  symmetry X Y := relay_inverse (by rintro (x | y) <;> rfl)

end closed

end AC
