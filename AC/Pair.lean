/-
# Resources side by side

`pair X X'` (`[X, X']`) puts two resources side by side and groups their ports by role: honest with
honest, adversarial with adversarial. In `coPara(Sys C)` it is the tensor of the two 1-cells: their
tensor in `Sys C` followed by the middle-four interchange of `⊕` (a relay).

* **Absorbing a component.** `pair W W'` is `W` followed by a converter that runs `W'` itself
  (`pair_eq_absorbR`), and symmetrically (`pair_eq_absorbL`). So what a distinguisher sees of a pair
  with one component changed is what the distinguisher with the other component absorbed sees of
  that component alone (`dist_pair_left`, `dist_pair_right`).
* **A converter on one port group acts on its component** (`pair_actHL`, …): four naturality squares
  of the middle-four interchange, proved like those of `AC/Sys.lean`.
-/
import AC.Sys

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section braided

variable [BraidedCategory C]

/-- The middle-four interchange of `⊕`. -/
@[reducible] def Relabel.mid (H E H' E' : Interface C) :
    Relabel ((H ⊕ᵢ E) ⊕ᵢ (H' ⊕ᵢ E')) ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) where
  f
    | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr h') => .inr (.inl h')
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr e') => .inr (.inr e')
  hIn
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  hOut
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

def natRightUnitorInv {P Q : Interface C} (W : Converter P Q) :
    Converter.Iso (W.relabelOut (Relabel.rightUnitorInv Q))
      ((W.parL Interface.empty).relabelIn (Relabel.rightUnitorInv P)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with q | e
    · nat_tac
      rw [run_restrict_congr (m' := Relabel.id P) (fun _ => rfl), run_restrict_id]
      erw [Category.id_comp]
    · exact PEmpty.elim e

def natLeftUnitorInv {P Q : Interface C} (W : Converter P Q) :
    Converter.Iso (W.relabelOut (Relabel.leftUnitorInv Q))
      ((Converter.parR Interface.empty W).relabelIn (Relabel.leftUnitorInv P)) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by
    rcases k with e | q
    · exact PEmpty.elim e
    · nat_tac
      rw [run_restrict_congr (m' := Relabel.id P) (fun _ => rfl), run_restrict_id]
      erw [Category.id_comp]

variable {H E H' E' K F : Interface C}

def liftHL (α : Converter H K) (E H' E' : Interface C) :
    Converter.Iso (((α.parL E).parL (H' ⊕ᵢ E')).relabelOut (Relabel.mid K E H' E'))
      (((α.parL H').parL (E ⊕ᵢ E')).relabelIn (Relabel.mid H E H' E')) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by rcases k with (k | h') | (e | e') <;> nat_tac

def liftHR (H E : Interface C) (α' : Converter H' K) (E' : Interface C) :
    Converter.Iso ((Converter.parR (H ⊕ᵢ E) (α'.parL E')).relabelOut (Relabel.mid H E K E'))
      (((Converter.parR H α').parL (E ⊕ᵢ E')).relabelIn (Relabel.mid H E H' E')) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by rcases k with (h | k) | (e | e') <;> nat_tac

def liftAL (H : Interface C) (γ : Converter E F) (H' E' : Interface C) :
    Converter.Iso (((Converter.parR H γ).parL (H' ⊕ᵢ E')).relabelOut (Relabel.mid H F H' E'))
      ((Converter.parR (H ⊕ᵢ H') (γ.parL E')).relabelIn (Relabel.mid H E H' E')) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by rcases k with (h | h') | (f | e') <;> nat_tac

def liftAR (H E H' : Interface C) (γ' : Converter E' F) :
    Converter.Iso ((Converter.parR (H ⊕ᵢ E) (Converter.parR H' γ')).relabelOut (Relabel.mid H E H' F))
      ((Converter.parR (H ⊕ᵢ H') (Converter.parR E γ')).relabelIn (Relabel.mid H E H' E')) where
  e := _root_.CategoryTheory.Iso.refl _
  init := by simp
  answer R k := by rcases k with (h | h') | (e | f) <;> nat_tac
end braided

section closed

variable [SymmetricCategory C] [Model C]
variable {H E H' E' K F : Interface C}

/-- **`[X, X']`**: two resources side by side, honest ports with honest ports, adversarial ports
with adversarial ports. -/
def Converter.pair (X : Converter Interface.empty (H ⊕ᵢ E))
    (X' : Converter Interface.empty (H' ⊕ᵢ E')) :
    Converter Interface.empty ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  (((Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp (X.parL Interface.empty)).comp
    (Converter.parR (H ⊕ᵢ E) X')).comp (Converter.relay (Relabel.mid H E H' E'))

/-- The right component, absorbed: a converter that runs `W'` itself beside what it is attached
to. -/
def Converter.absorbR (W' : Converter Interface.empty (H' ⊕ᵢ E')) (H E : Interface C) :
    Converter (H ⊕ᵢ E) ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  ((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp (Converter.parR (H ⊕ᵢ E) W')).comp
    (Converter.relay (Relabel.mid H E H' E'))

/-- The left component, absorbed. -/
def Converter.absorbL (W : Converter Interface.empty (H ⊕ᵢ E)) (H' E' : Interface C) :
    Converter (H' ⊕ᵢ E') ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  ((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp (W.parL (H' ⊕ᵢ E'))).comp
    (Converter.relay (Relabel.mid H E H' E'))

theorem Converter.Equiv.assoc {P Q S U : Interface C} (f : Converter P Q) (g : Converter Q S)
    (h : Converter S U) : (f.comp g).comp h ≈ f.comp (g.comp h) := (Converter.assocIso f g h).equiv

/-- **Absorbing the right component.** -/
theorem pair_eq_absorbR (W : Converter Interface.empty (H ⊕ᵢ E))
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    W.pair W' ≈ W.comp (W'.absorbR H E) := by
  have hl : Converter.relay (Relabel.leftUnitorInv (Interface.empty (C := C))) ≈
      Converter.relay (Relabel.rightUnitorInv Interface.empty) :=
    relay_congr (by rintro (e | e) <;> exact PEmpty.elim e)
  have hu : (Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp (W.parL Interface.empty) ≈
      W.comp (Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))) :=
    (hl.comp_left _).trans (natural_of (natRightUnitorInv W)).symm
  calc W.pair W' ≈ ((W.comp (Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E)))).comp
          (Converter.parR (H ⊕ᵢ E) W')).comp (Converter.relay (Relabel.mid H E H' E')) :=
        (hu.comp_left _).comp_left _
    _ ≈ _ := ((Converter.Equiv.assoc _ _ _).comp_left _).trans (Converter.Equiv.assoc _ _ _)

/-- **Absorbing the left component.** -/
theorem pair_eq_absorbL (W : Converter Interface.empty (H ⊕ᵢ E))
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    W.pair W' ≈ W'.comp (W.absorbL H' E') := by
  have hu : (Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp
      (Converter.parR Interface.empty W') ≈
      W'.comp (Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))) :=
    (natural_of (natLeftUnitorInv W')).symm
  calc W.pair W' ≈ ((Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp
          ((W.parL Interface.empty).comp (Converter.parR (H ⊕ᵢ E) W'))).comp
          (Converter.relay (Relabel.mid H E H' E')) :=
        (Converter.Equiv.assoc _ _ _).comp_left _
    _ ≈ ((Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp
          ((Converter.parR Interface.empty W').comp (W.parL (H' ⊕ᵢ E')))).comp
          (Converter.relay (Relabel.mid H E H' E')) :=
        (Converter.Equiv.comp_right _ (commuteIso W W').equiv).comp_left _
    _ ≈ ((W'.comp (Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E')))).comp
          (W.parL (H' ⊕ᵢ E'))).comp (Converter.relay (Relabel.mid H E H' E')) :=
        (((Converter.Equiv.assoc _ _ _).symm.trans (hu.comp_left _))).comp_left _
    _ ≈ _ := ((Converter.Equiv.assoc _ _ _).comp_left _).trans (Converter.Equiv.assoc _ _ _)

theorem dist_pair_left {D : Converter ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) Interface.verdict}
    (W₁ W₂ : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    dist D (W₁.pair W') (W₂.pair W') = dist ((W'.absorbR H E).comp D) W₁ W₂ := by
  rw [dist_congr (pair_eq_absorbR W₁ W') (pair_eq_absorbR W₂ W'), dist_reindex]

theorem dist_pair_right {D : Converter ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) Interface.verdict}
    (W : Converter Interface.empty (H ⊕ᵢ E)) (W₁ W₂ : Converter Interface.empty (H' ⊕ᵢ E')) :
    dist D (W.pair W₁) (W.pair W₂) = dist ((W.absorbL H' E').comp D) W₁ W₂ := by
  rw [dist_congr (pair_eq_absorbL W W₁) (pair_eq_absorbL W W₂), dist_reindex]

variable {K' F' : Interface C}

/-- A converter on the left component passes through the absorbed right component, given the
corresponding naturality square of the middle-four interchange. -/
theorem absorbR_natural (g : Converter (H ⊕ᵢ E) (K ⊕ᵢ F))
    (G : Converter ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) ((K ⊕ᵢ H') ⊕ᵢ (F ⊕ᵢ E')))
    (hg : (g.parL (H' ⊕ᵢ E')).comp (Converter.relay (Relabel.mid K F H' E')) ≈
      (Converter.relay (Relabel.mid H E H' E')).comp G)
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    g.comp (W'.absorbR K F) ≈ (W'.absorbR H E).comp G := by
  unfold Converter.absorbR
  calc g.comp (((Converter.relay (Relabel.rightUnitorInv (K ⊕ᵢ F))).comp
          (Converter.parR (K ⊕ᵢ F) W')).comp (Converter.relay (Relabel.mid K F H' E')))
        ≈ ((g.comp (Converter.relay (Relabel.rightUnitorInv (K ⊕ᵢ F)))).comp
          (Converter.parR (K ⊕ᵢ F) W')).comp (Converter.relay (Relabel.mid K F H' E')) :=
        (Converter.Equiv.assoc _ _ _).symm.trans ((Converter.Equiv.assoc _ _ _).symm.comp_left _)
    _ ≈ (((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp (g.parL Interface.empty)).comp
          (Converter.parR (K ⊕ᵢ F) W')).comp (Converter.relay (Relabel.mid K F H' E')) :=
        ((natural_of (natRightUnitorInv g)).comp_left _).comp_left _
    _ ≈ ((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp
          ((Converter.parR (H ⊕ᵢ E) W').comp (g.parL (H' ⊕ᵢ E')))).comp
          (Converter.relay (Relabel.mid K F H' E')) :=
        ((Converter.Equiv.assoc _ _ _).trans
          (Converter.Equiv.comp_right _ (commuteIso g W').equiv)).comp_left _
    _ ≈ ((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp
          (Converter.parR (H ⊕ᵢ E) W')).comp
          ((g.parL (H' ⊕ᵢ E')).comp (Converter.relay (Relabel.mid K F H' E'))) :=
        ((Converter.Equiv.assoc _ _ _).symm.comp_left _).trans (Converter.Equiv.assoc _ _ _)
    _ ≈ ((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp
          (Converter.parR (H ⊕ᵢ E) W')).comp ((Converter.relay (Relabel.mid H E H' E')).comp G) :=
        Converter.Equiv.comp_right _ hg
    _ ≈ _ := (Converter.Equiv.assoc _ _ _).symm

/-- A converter on the right component passes through the absorbed left component. -/
theorem absorbL_natural (g : Converter (H' ⊕ᵢ E') (K' ⊕ᵢ F'))
    (G : Converter ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) ((H ⊕ᵢ K') ⊕ᵢ (E ⊕ᵢ F')))
    (hg : (Converter.parR (H ⊕ᵢ E) g).comp (Converter.relay (Relabel.mid H E K' F')) ≈
      (Converter.relay (Relabel.mid H E H' E')).comp G)
    (W : Converter Interface.empty (H ⊕ᵢ E)) :
    g.comp (W.absorbL K' F') ≈ (W.absorbL H' E').comp G := by
  unfold Converter.absorbL
  calc g.comp (((Converter.relay (Relabel.leftUnitorInv (K' ⊕ᵢ F'))).comp
          (W.parL (K' ⊕ᵢ F'))).comp (Converter.relay (Relabel.mid H E K' F')))
        ≈ ((g.comp (Converter.relay (Relabel.leftUnitorInv (K' ⊕ᵢ F')))).comp
          (W.parL (K' ⊕ᵢ F'))).comp (Converter.relay (Relabel.mid H E K' F')) :=
        (Converter.Equiv.assoc _ _ _).symm.trans ((Converter.Equiv.assoc _ _ _).symm.comp_left _)
    _ ≈ (((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp
          (Converter.parR Interface.empty g)).comp
          (W.parL (K' ⊕ᵢ F'))).comp (Converter.relay (Relabel.mid H E K' F')) :=
        ((natural_of (natLeftUnitorInv g)).comp_left _).comp_left _
    _ ≈ ((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp
          ((W.parL (H' ⊕ᵢ E')).comp (Converter.parR (H ⊕ᵢ E) g))).comp
          (Converter.relay (Relabel.mid H E K' F')) :=
        ((Converter.Equiv.assoc _ _ _).trans
          (Converter.Equiv.comp_right _ (commuteIso W g).symm.equiv)).comp_left _
    _ ≈ ((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp (W.parL (H' ⊕ᵢ E'))).comp
          ((Converter.parR (H ⊕ᵢ E) g).comp (Converter.relay (Relabel.mid H E K' F'))) :=
        ((Converter.Equiv.assoc _ _ _).symm.comp_left _).trans (Converter.Equiv.assoc _ _ _)
    _ ≈ ((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp (W.parL (H' ⊕ᵢ E'))).comp
          ((Converter.relay (Relabel.mid H E H' E')).comp G) :=
        Converter.Equiv.comp_right _ hg
    _ ≈ _ := (Converter.Equiv.assoc _ _ _).symm

theorem pair_act_left (g : Converter (H ⊕ᵢ E) (K ⊕ᵢ F))
    (G : Converter ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) ((K ⊕ᵢ H') ⊕ᵢ (F ⊕ᵢ E')))
    (hg : (g.parL (H' ⊕ᵢ E')).comp (Converter.relay (Relabel.mid K F H' E')) ≈
      (Converter.relay (Relabel.mid H E H' E')).comp G)
    (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    (W.comp g).pair W' ≈ (W.pair W').comp G :=
  calc (W.comp g).pair W' ≈ (W.comp g).comp (W'.absorbR K F) := pair_eq_absorbR _ _
    _ ≈ W.comp ((W'.absorbR H E).comp G) :=
        (Converter.Equiv.assoc _ _ _).trans
          (Converter.Equiv.comp_right _ (absorbR_natural g G hg W'))
    _ ≈ (W.comp (W'.absorbR H E)).comp G := (Converter.Equiv.assoc _ _ _).symm
    _ ≈ _ := (pair_eq_absorbR W W').symm.comp_left _

theorem pair_act_right (g : Converter (H' ⊕ᵢ E') (K' ⊕ᵢ F'))
    (G : Converter ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) ((H ⊕ᵢ K') ⊕ᵢ (E ⊕ᵢ F')))
    (hg : (Converter.parR (H ⊕ᵢ E) g).comp (Converter.relay (Relabel.mid H E K' F')) ≈
      (Converter.relay (Relabel.mid H E H' E')).comp G)
    (W : Converter Interface.empty (H ⊕ᵢ E)) (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    W.pair (W'.comp g) ≈ (W.pair W').comp G :=
  calc W.pair (W'.comp g) ≈ (W'.comp g).comp (W.absorbL K' F') := pair_eq_absorbL _ _
    _ ≈ W'.comp ((W.absorbL H' E').comp G) :=
        (Converter.Equiv.assoc _ _ _).trans
          (Converter.Equiv.comp_right _ (absorbL_natural g G hg W))
    _ ≈ (W'.comp (W.absorbL H' E')).comp G := (Converter.Equiv.assoc _ _ _).symm
    _ ≈ _ := (pair_eq_absorbL W W').symm.comp_left _

/-! ### The four port groups -/

theorem pair_actHL (f : Converter H K) (W : Converter Interface.empty (H ⊕ᵢ E))
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    (W.comp (f.parL E)).pair W' ≈ (W.pair W').comp ((f.parL H').parL (E ⊕ᵢ E')) :=
  pair_act_left _ _ (natural_of (liftHL f E H' E')) W W'

theorem pair_actHR (f : Converter H' K') (W : Converter Interface.empty (H ⊕ᵢ E))
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    W.pair (W'.comp (f.parL E')) ≈ (W.pair W').comp ((Converter.parR H f).parL (E ⊕ᵢ E')) :=
  pair_act_right _ _ (natural_of (liftHR H E f E')) W W'

theorem pair_actAL (g : Converter E F) (W : Converter Interface.empty (H ⊕ᵢ E))
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    (W.comp (Converter.parR H g)).pair W' ≈ (W.pair W').comp (Converter.parR (H ⊕ᵢ H') (g.parL E')) :=
  pair_act_left _ _ (natural_of (liftAL H g H' E')) W W'

theorem pair_actAR (g : Converter E' F') (W : Converter Interface.empty (H ⊕ᵢ E))
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    W.pair (W'.comp (Converter.parR H' g)) ≈
      (W.pair W').comp (Converter.parR (H ⊕ᵢ H') (Converter.parR E g)) :=
  pair_act_right _ _ (natural_of (liftAR H E H' g)) W W'

end closed

end AC
