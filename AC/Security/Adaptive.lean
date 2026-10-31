/-
# §8 Adaptive corruption

*The definitions used here are in `AC/Security/Defs.lean`; this file is their theory.*

After Hirt–Liu-Zhang–Maurer (TCC 2021, "HLM").

* **Corruption patterns compose.** A distinguisher with a transparent converter absorbed respects
  whatever the distinguisher respected (`Converter.Respects.comp`). This is the closure property
  every composition theorem below needs: protocols pass corruptions on, simulators never see them.
* **Models.** Static corruption is a submodel of CC-adaptive corruption (HLM Lemma 4), and
  UC-adaptive security implies CC-adaptive security (HLM Lemma 7).
* **Composition.** Corruptible protocols compose sequentially (HLM Lemma 3(1)), constructions stay
  valid beside an untouched resource (HLM Lemma 3(2)), and constructions over parties with
  adversary structures `Z₁`, `Z₂` run side by side against `Z₁ ∩ Z₂` (ours, from the two).
-/
import AC.Security.Compose

universe v u

set_option linter.unusedSectionVars false

namespace AC

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C]
variable {ι : Type}

/-! ## Corruption patterns of programs -/

namespace Prog

variable {P Q : Interface C} {ℓ : P.Port → Option ι}

/-- A predicate on corrupted sets is **down-closed** when fewer corruptions are never worse. -/
def DownClosed (good : Set ι → Prop) : Prop := ∀ ⦃s t⦄, s ⊆ t → good t → good s

theorem Within.mono {c₁ c₂ l₁ l₂ : Set ι → Prop} (hc : ∀ t, c₁ t → c₂ t) (hl : ∀ t, l₁ t → l₂ t) :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι), p.Within ℓ c₁ l₁ s → p.Within ℓ c₂ l₂ s
  | _, _, .ret _, _, hp => hl _ hp
  | _, _, .call _ _ _ k, _, hp => ⟨hc _ hp.1, Within.mono hc hl k _ hp.2⟩
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, hp => fun x => Within.mono hc hl (k x) _ (hp x)

theorem within_union {c l : Set ι → Prop} :
    ∀ {A B : C} (p : Prog P A B) (s s' : Set ι),
      p.Within ℓ c l (s ∪ s') ↔ p.Within ℓ (fun t => c (s ∪ t)) (fun t => l (s ∪ t)) s'
  | _, _, .ret _, _, _ => Iff.rfl
  | _, _, .call i _ _ k, s, s' => by
      simp only [Within]; rw [Set.union_assoc]; exact and_congr Iff.rfl (within_union k s _)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s, s' => forall_congr' fun x => within_union (k x) s s'

theorem Within.anti {c l : Set ι → Prop} (hc : DownClosed c) (hl : DownClosed l) :
    ∀ {A B : C} (p : Prog P A B) {s s' : Set ι}, s ⊆ s' → p.Within ℓ c l s' → p.Within ℓ c l s
  | _, _, .ret _, _, _, hs, hp => hl hs hp
  | _, _, .call _ _ _ k, _, _, hs, hp =>
      ⟨hc (Set.union_subset_union_left _ hs) hp.1,
        Within.anti hc hl k (Set.union_subset_union_left _ hs) hp.2⟩
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, _, hs, hp => fun x => Within.anti hc hl (k x) hs (hp x)

omit [SymmetricCategory C] [Model C] in
theorem within_precomp {c l : Set ι → Prop} {A' A B : C} (m : A' ⟶ A) (p : Prog P A B) (s : Set ι) :
    (p.precomp m).Within ℓ c l s ↔ p.Within ℓ c l s := by
  cases p <;> rfl

theorem within_comp {c l : Set ι → Prop} :
    ∀ {A B D : C} (p : Prog P A B) (q : Prog P B D) (s : Set ι),
      (p.comp q).Within ℓ c l s ↔ p.Within ℓ c (fun t => q.Within ℓ c l t) s
  | _, _, _, .ret f, q, s => within_precomp f q s
  | _, _, _, .call _ _ _ k, q, _ => and_congr Iff.rfl (within_comp k q _)
  | _, _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, q, s => forall_congr' fun x => within_comp (k x) q s

theorem within_whiskerLeft {c l : Set ι → Prop} (E : C) :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι), (p.whiskerLeft E).Within ℓ c l s ↔ p.Within ℓ c l s
  | _, _, .ret _, _ => Iff.rfl
  | _, _, .call _ _ _ k, _ => and_congr Iff.rfl ((within_precomp _ _ _).trans (within_whiskerLeft E k _))
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s =>
      forall_congr' fun x => (within_precomp _ _ _).trans (within_whiskerLeft E (k x) s)

theorem within_embedL {P' : Interface C} {ℓ' : P'.Port → Option ι} {c l : Set ι → Prop} :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι),
      (p.embedL (P' := P')).Within (Sum.elim ℓ ℓ') c l s ↔ p.Within ℓ c l s
  | _, _, .ret _, _ => Iff.rfl
  | _, _, .call _ _ _ k, _ => and_congr Iff.rfl (within_embedL k _)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s => forall_congr' fun x => within_embedL (k x) s

theorem within_embedR {P' : Interface C} {ℓ' : P'.Port → Option ι} {c l : Set ι → Prop} :
    ∀ {A B : C} (p : Prog P' A B) (s : Set ι),
      (p.embedR (P := P)).Within (Sum.elim ℓ ℓ') c l s ↔ p.Within ℓ' c l s
  | _, _, .ret _, _ => Iff.rfl
  | _, _, .call _ _ _ k, _ => and_congr Iff.rfl (within_embedR k _)
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s => forall_congr' fun x => within_embedR (k x) s

/-- A program asking only unlabelled ports corrupts nobody. -/
theorem within_none {c l : Set ι → Prop} (hℓ : ∀ i, ℓ i = none) :
    ∀ {A B : C} (p : Prog P A B) (s : Set ι), c s → l s → p.Within ℓ c l s
  | _, _, .ret _, _, _, h => h
  | _, _, .call i _ _ k, s, hc, hl => by
      simp only [Within, lab, hℓ i, reduceCtorEq, Set.ofPred_false, Set.union_empty]
      exact ⟨hc, within_none hℓ k s hc hl⟩
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s, hc, hl => fun x => within_none hℓ (k x) s hc hl

/-- A program over `∅` asks nothing, so corrupts nobody. -/
theorem within_empty {ℓ₀ : (Interface.empty (C := C)).Port → Option ι} {c l : Set ι → Prop} :
    ∀ {A B : C} (p : Prog (Interface.empty (C := C)) A B) (s : Set ι), l s → p.Within ℓ₀ c l s
  | _, _, .ret _, _, h => h
  | _, _, .call i _ _ _, _, _ => PEmpty.elim i
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, s, h => fun x => within_empty (k x) s h

/-- **Substitution carries corruption patterns**: substituting, for each question of `p`, a program
that only corrupts the party that question corrupts. -/
theorem within_subst {ℓQ : Q.Port → Option ι} {T : C} {σ : ∀ j, Prog P (Q.In j ⊗ T) (Q.Out j ⊗ T)}
    (hσ : ∀ j, (σ j).Within ℓ (· ⊆ lab ℓQ j) (· ⊆ lab ℓQ j) ∅) {c l : Set ι → Prop}
    (hc : DownClosed c) (hl : DownClosed l) :
    ∀ {A B : C} (p : Prog Q A B) {s S : Set ι}, s ⊆ S → p.Within ℓQ c l S →
      (subst σ p).Within ℓ c l s
  | _, _, .ret _, _, _, hs, hp => hl hs hp
  | _, _, .call j _ _ k, s, S, hs, hp => by
      simp only [subst]
      rw [within_comp, within_precomp, within_whiskerLeft, ← Set.union_empty s, within_union]
      refine Within.mono (fun t ht => hc (Set.union_subset_union hs ht) hp.1) (fun t ht => ?_) _ _ (hσ j)
      rw [within_precomp]
      exact within_subst hσ hc hl k (Set.union_subset_union hs ht) hp.2
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, _, hs, hp => fun x => by
      rw [within_precomp]; exact within_subst hσ hc hl (k x) hs (hp x)

end Prog

/-! ## Transparent converters -/

namespace Converter

variable {P Q S P' Q' : Interface C}

/-- **A distinguisher with a transparent converter absorbed respects what it respected.** -/
theorem Respects.comp {ℓP : P.Port → Option ι} {ℓQ : Q.Port → Option ι} {G : Set ι → Prop}
    {D : Converter Q Interface.verdict} (hD : D.Respects ℓQ G) {α : Converter P Q}
    (hα : α.Transparent ℓP ℓQ) (hG : Prog.DownClosed G) : (α.comp D).Respects ℓP G := by
  simp only [Respects, Converter.comp, Prog.within_comp, Prog.within_precomp]
  exact Prog.within_subst hα hG hG _ subset_rfl hD

theorem Transparent.comp {ℓP : P.Port → Option ι} {ℓQ : Q.Port → Option ι} {ℓS : S.Port → Option ι}
    {α : Converter P Q} {β : Converter Q S} (hα : α.Transparent ℓP ℓQ) (hβ : β.Transparent ℓQ ℓS) :
    (α.comp β).Transparent ℓP ℓS := fun k => by
  simp only [Converter.comp, Prog.within_comp, Prog.within_precomp]
  exact Prog.within_subst hα (fun _ _ h h' => h.trans h') (fun _ _ h h' => h.trans h') _ subset_rfl
    (hβ k)

omit [SymmetricCategory C] [Model C] in
theorem transparent_relay {ℓP : P.Port → Option ι} {ℓQ : Q.Port → Option ι} (m : Relabel P Q)
    (h : ∀ j, ℓQ j = ℓP (m.f j)) : (Converter.relay m).Transparent ℓP ℓQ := fun j => by
  simp [Prog.Within, lab, h]

theorem transparent_none (α : Converter P Q) :
    α.Transparent (fun _ => none) (fun _ => (none : Option ι)) := fun j =>
  Prog.within_none (fun _ => rfl) _ _ (by simp [lab]) (by simp [lab])

theorem Transparent.parL {ℓP : P.Port → Option ι} {ℓQ : Q.Port → Option ι}
    {ℓ' : P'.Port → Option ι} {α : Converter P Q} (hα : α.Transparent ℓP ℓQ) :
    (α.parL P').Transparent (Sum.elim ℓP ℓ') (Sum.elim ℓQ ℓ')
  | .inl j => (Prog.within_embedL _ _).2 (hα j)
  | .inr i => by simp [Prog.pass, Prog.Within, lab]

theorem Transparent.parR {ℓQ : Q.Port → Option ι} {ℓP : P'.Port → Option ι}
    {ℓQ' : Q'.Port → Option ι} {β : Converter P' Q'} (hβ : β.Transparent ℓP ℓQ') :
    (Converter.parR Q β).Transparent (Sum.elim ℓQ ℓP) (Sum.elim ℓQ ℓQ')
  | .inl j => by simp [Prog.pass, Prog.Within, lab]
  | .inr i => (Prog.within_embedR _ _).2 (hβ i)

/-- A resource asks nothing. -/
theorem transparent_resource {ℓ₀ : (Interface.empty (C := C)).Port → Option ι}
    {ℓ : P.Port → Option ι} (W : Converter Interface.empty P) : W.Transparent ℓ₀ ℓ := fun _ =>
  Prog.within_empty _ _ (Set.empty_subset _)

end Converter

/-! ## The real world of a corruptible protocol -/

section realWorld

variable {HS HU A E E' : Interface C} (ρ : Converter HS (HU ⊕ᵢ A))

theorem q_act : (ρ.act E).q = ρ.q ▷ E.q ≫ (α_ HU.q A.q E.q).hom := rfl

/-- A simulator below a corruptible protocol is a simulator beside it: `ρ` acts on honest ports,
`β` on adversarial ones. -/
@[reassoc] theorem act_natural (β : Converter E E') :
    HS.q ◁ β.q ≫ (ρ.act E').q = (ρ.act E).q ≫ HU.q ◁ A.q ◁ β.q := by
  rw [q_act, q_act, whisker_exchange_assoc, Category.assoc, ← associator_naturality_right]
  rfl

/-- A corruptible protocol that passes corruptions on acts transparently beside any `E`. -/
theorem Converter.Transparent.act {ℓS : HS.Port → Option ι} {ℓU : HU.Port → Option ι}
    (hρ : ρ.Transparent ℓS (honestLabels ℓU A)) :
    (ρ.act E).Transparent (honestLabels ℓS E) (honestLabels ℓU (A ⊕ᵢ E)) :=
  (hρ.parL (ℓ' := fun _ => none)).comp (Converter.transparent_relay _ (by rintro (u | a | e) <;> rfl))

end realWorld

/-! ## Sequential composition of a corruptible protocol -/

section seq

variable {HS HU A ER ES EU Z Z' : Interface C} {RW : Converter Interface.empty (HS ⊕ᵢ ER)}
  {S : Converter Interface.empty (HS ⊕ᵢ ES)} {U : Converter Interface.empty (HU ⊕ᵢ EU)}
  {ρ : Converter HS (HU ⊕ᵢ A)} {βR : Converter ER Z} {βS : Converter ES Z}
  {γ : Converter (A ⊕ᵢ Z) Z'} {βU : Converter EU Z'} {σ : Converter ES ER}
  {τ : Converter EU (A ⊕ᵢ ES)} {𝒟₁a : Set (Distinguisher (HS ⊕ᵢ Z))}
  {𝒟₁s : Set (Distinguisher (HS ⊕ᵢ ER))} {𝒟₂a 𝒟a : Set (Distinguisher (HU ⊕ᵢ Z'))}
  {𝒟₂s : Set (Distinguisher (HU ⊕ᵢ (A ⊕ᵢ ES)))} {𝒟s : Set (Distinguisher (HU ⊕ᵢ (A ⊕ᵢ ER)))}
  {ε₁a : Err (HS ⊕ᵢ Z)} {ε₁s : Err (HS ⊕ᵢ ER)} {ε₂a : Err (HU ⊕ᵢ Z')}
  {ε₂s : Err (HU ⊕ᵢ (A ⊕ᵢ ES))}

/-- **`seq` for a corruptible protocol** (HLM Lemma 3(1), for one honest set). If `RW` constructs `S`
with simulator `σ`, and the corruptible protocol `ρ` run on `S` constructs `U` with simulator `τ`,
then `ρ` run on `RW` constructs `U` with simulator `τ ; (A ◁ σ)`. The adversarial ports `A` of `ρ`
are blocked, for availability, by `γ` in both. Errors are evaluated at the absorbed
distinguishers. -/
theorem ConstructsAgainst.seqC (h₁ : ConstructsAgainst 𝒟₁a 𝒟₁s RW (Converter.id HS) S βR βS σ ε₁a ε₁s)
    (h₂ : ConstructsAgainst 𝒟₂a 𝒟₂s (S.realWorld ρ) (Converter.id HU) U ((Converter.parR A βS).comp γ)
      βU τ ε₂a ε₂s)
    (ca : ∀ D ∈ 𝒟a, ((ρ.act Z).comp (Converter.parR HU γ)).comp D ∈ 𝒟₁a ∧ D ∈ 𝒟₂a := by simp)
    (cs : ∀ D ∈ 𝒟s, (ρ.act ER).comp D ∈ 𝒟₁s ∧
      (Converter.parR HU (Converter.parR A σ)).comp D ∈ 𝒟₂s := by simp) :
    ConstructsAgainst 𝒟a 𝒟s (RW.realWorld ρ) (Converter.id HU) U ((Converter.parR A βR).comp γ) βU
      (τ.comp (Converter.parR A σ))
      (fun D => ε₁a (((ρ.act Z).comp (Converter.parR HU γ)).comp D) + ε₂a D)
      (fun D => ε₁s ((ρ.act ER).comp D) + ε₂s ((Converter.parR HU (Converter.parR A σ)).comp D)) where
  availability D hD :=
    (dist_triangle D _ (((S.realWorld ρ).comp ((Converter.id HU).parL (A ⊕ᵢ ES))).comp
      (Converter.parR HU ((Converter.parR A βS).comp γ))) _).trans <| add_le_add
      (dist_le_of_reindex (h₁.availability _ (ca D hD).1)
        (by simp only [Converter.realWorld]; sysq; simp only [act_natural_assoc])
        (by simp only [Converter.realWorld]; sysq; simp only [act_natural_assoc]))
      (h₂.availability D (ca D hD).2)
  security D hD :=
    (dist_triangle D _ ((S.realWorld ρ).comp (Converter.parR HU (Converter.parR A σ))) _).trans <|
      (add_comm _ _).trans_le <| add_le_add
        (dist_le_of_reindex (h₁.security _ (cs D hD).1)
          (by simp only [Converter.realWorld]; sysq; simp only [act_natural])
          (by simp only [Converter.realWorld]; sysq))
        (dist_le_of_reindex (h₂.security _ (cs D hD).2) (by sysq) (by sysq))

end seq

/-! ## Closure: absorbed distinguishers keep their corruption pattern -/

section closure

variable {H E H' E' : Interface C}

theorem downClosed_empty : Prog.DownClosed (fun t : Set ι => t = ∅) :=
  fun _ _ h ht => Set.subset_empty_iff.1 (ht ▸ h)

theorem downClosed_adaptive {X : Set ι} {Z : Set (Set ι)} (hZ : Prog.DownClosed (· ∈ Z)) :
    Prog.DownClosed (fun t => Disjoint t X ∧ t ∈ Z) :=
  fun _ _ h ht => ⟨ht.1.mono_left h, hZ h ht.2⟩

/-- The other component of a pair, absorbed, passes corruptions of this one through and answers its
own. -/
theorem transparent_absorbR (ℓ : H.Port → Option ι) (ℓ' : H'.Port → Option ι)
    (W' : Converter Interface.empty (H' ⊕ᵢ E')) :
    (W'.absorbR H E).Transparent (honestLabels ℓ E) (honestLabels (Sum.elim ℓ ℓ') (E ⊕ᵢ E')) :=
  ((Converter.transparent_relay (ℓQ := Sum.elim (honestLabels ℓ E) fun _ => none) _
      (by rintro (j | e); exacts [rfl, PEmpty.elim e])).comp
    (Converter.Transparent.parR (ℓP := fun _ => none) (ℓQ' := honestLabels ℓ' E')
      (Converter.transparent_resource W'))).comp
    (Converter.transparent_relay _ (by rintro ((h | h') | (e | e')) <;> rfl))

theorem transparent_absorbL (ℓ : H.Port → Option ι) (ℓ' : H'.Port → Option ι)
    (W : Converter Interface.empty (H ⊕ᵢ E)) :
    (W.absorbL H' E').Transparent (honestLabels ℓ' E') (honestLabels (Sum.elim ℓ ℓ') (E ⊕ᵢ E')) :=
  ((Converter.transparent_relay (ℓQ := Sum.elim (fun _ => none) (honestLabels ℓ' E')) _
      (by rintro (e | j); exacts [PEmpty.elim e, rfl])).comp
    (Converter.Transparent.parL (ℓP := fun _ => none) (ℓQ := honestLabels ℓ E)
      (Converter.transparent_resource W))).comp
    (Converter.transparent_relay _ (by rintro ((h | h') | (e | e')) <;> rfl))

end closure

/-! ## Adversary models -/

section models

variable {P : Interface C} {ℓ : P.Port → Option ι}

/-- Static corruption, along a path: what gets corrupted is exactly what was announced. -/
theorem Prog.Upfront.within :
    ∀ {A B : C} (p : Prog P A B) {Z₀ : Set ι} (s : Set ι), p.Upfront ℓ Z₀ →
      p.Within ℓ (· ⊆ s ∪ Z₀) (· ⊆ s ∪ Z₀) s
  | _, _, .ret _, _, s, hp => by
      simp only [Prog.Upfront] at hp; simp [Prog.Within, hp]
  | _, _, .call i _ _ k, Z₀, s, hp => by
      simp only [Prog.Upfront] at hp
      simp only [Prog.Within]
      cases hi : ℓ i with
      | some a =>
        rw [hi] at hp
        have hl : lab ℓ i = {a} := by ext b; simp [lab, hi, eq_comm]
        have hsub : s ∪ {a} ∪ (Z₀ \ {a}) ⊆ s ∪ Z₀ := by
          intro b hb
          rcases hb with (hb | hb) | hb
          · exact Or.inl hb
          · exact Or.inr (hb ▸ hp.1)
          · exact Or.inr hb.1
        rw [hl]
        refine ⟨Set.union_subset_union_right _ (Set.singleton_subset_iff.2 hp.1),
          Prog.Within.mono (fun t ht => ht.trans hsub) (fun t ht => ht.trans hsub) _ _
            (Prog.Upfront.within k _ hp.2)⟩
      | none =>
        rw [hi] at hp
        have hl : lab ℓ i = ∅ := by ext b; simp [lab, hi]
        rw [hl, hp.1, Set.union_empty]
        refine ⟨subset_rfl, ?_⟩
        rw [← Set.union_empty s, Prog.within_union]
        exact Prog.Within.mono (fun t ht => by simp [ht]) (fun t ht => by simp [ht]) _ _ hp.2
  | _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k, _, s, hp => fun x => Prog.Upfront.within (k x) s (hp x)

variable {HR HF Z : Interface C} {ER EF : Set ι → Interface C} {𝔄 𝔄' : AdvModel ι HF}
  {ℓ : HF.Port → Option ι} {RW : ∀ X, Converter Interface.empty (HF ⊕ᵢ ER X)}
  {F : ∀ X, Converter Interface.empty (HF ⊕ᵢ EF X)} {βR : ∀ X, Converter (ER X) Z}
  {βF : ∀ X, Converter (EF X) Z} {σ : ∀ X, Converter (EF X) (ER X)}
  {εa εa' : Set ι → Err (HF ⊕ᵢ Z)} {εs εs' : ∀ X, Err (HF ⊕ᵢ ER X)}
  {𝒟a 𝒟a' : Set (Distinguisher (HF ⊕ᵢ Z))}

/-- **Constructions are monotone** in the classes, the adversary model and the errors; the errors
need bounding only where a guarantee is required. -/
theorem AdvConstructsAgainst.mono (h : AdvConstructsAgainst 𝒟a' 𝔄' RW F βR βF σ εa εs)
    (hle : 𝔄.le 𝔄') (h𝒟a : 𝒟a ⊆ 𝒟a') (ha : ∀ X, ∀ D ∈ 𝒟a, εa X D ≤ εa' X D)
    (hs : ∀ p ∈ 𝔄, ∀ D ∈ p.2 (ER p.1), εs p.1 D ≤ εs' p.1 D) :
    AdvConstructsAgainst 𝒟a 𝔄 RW F βR βF σ εa' εs' := by
  rintro ⟨X, 𝒟⟩ hp
  obtain ⟨⟨X', 𝒟'⟩, hq, hX, h𝒟⟩ := hle _ hp
  obtain rfl : X' = X := hX
  exact (h _ hq).mono h𝒟a (h𝒟 _) (ha _) (hs _ hp)

/-- **Constructions are monotone in the adversary model, and in the errors.** -/
theorem AdvConstructs.mono (h : AdvConstructs 𝔄' ℓ RW F βR βF σ εa εs) (hle : 𝔄.le 𝔄')
    (ha : ∀ X D, εa X D ≤ εa' X D) (hs : ∀ X D, εs X D ≤ εs' X D) :
    AdvConstructs 𝔄 ℓ RW F βR βF σ εa' εs' :=
  AdvConstructsAgainst.mono h hle subset_rfl (fun X D _ => ha X D) (fun p _ D _ => hs p.1 D)

/-- A restricted model is a submodel. -/
theorem AdvModel.restrict_le {H : Interface C} (𝔄 : AdvModel ι H) (𝒟 : DClass H) :
    (𝔄.restrict 𝒟).le 𝔄 := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq, rfl, fun _ => Set.inter_subset_left⟩

/-- **Against a class of distinguishers**: an adaptive construction holds against the distinguishers
of `𝒟` alone — efficient ones, say — for both availability and every guarantee, with errors that
need bounding only on `𝒟`. This is how a computational bound becomes an adaptive statement. -/
theorem AdvConstructs.restrict (h : AdvConstructs 𝔄 ℓ RW F βR βF σ εa εs) (𝒟 : DClass HF)
    (ha : ∀ X, ∀ D ∈ 𝒟 Z, εa X D ≤ εa' X D) (hs : ∀ X, ∀ D ∈ 𝒟 (ER X), εs X D ≤ εs' X D) :
    AdvConstructsAgainst (respecting ℓ (· = ∅) Z ∩ 𝒟 Z) (𝔄.restrict 𝒟) RW F βR βF σ εa' εs' :=
  AdvConstructsAgainst.mono h (𝔄.restrict_le 𝒟) Set.inter_subset_left (fun X D hD => ha X D hD.2)
    (by rintro _ ⟨q, -, rfl⟩ D hD; exact hs _ D hD.2)

/-- **Static corruption is a submodel of adaptive corruption** (HLM Lemma 4). -/
theorem AdvModel.static_le_adaptive {H : Interface C} (ℓ : H.Port → Option ι) {Z : Set (Set ι)}
    (hZ : Prog.DownClosed (· ∈ Z)) : (AdvModel.Static ℓ Z).le (AdvModel.Adaptive ℓ Z) := by
  rintro _ ⟨Z₀, hZ₀, rfl⟩
  refine ⟨_, ⟨Z₀ᶜ, rfl⟩, rfl, fun E D hD => ?_⟩
  have key : ∀ t : Set ι, t ⊆ ∅ ∪ Z₀ → Disjoint t Z₀ᶜ ∧ t ∈ Z := fun t ht =>
    ⟨Set.disjoint_compl_right_iff_subset.2 (by simpa using ht), hZ (by simpa using ht) hZ₀⟩
  exact Prog.Within.mono key key _ _ (Prog.Upfront.within _ ∅ hD)

/-- **CC-adaptive security implies static security** (HLM Lemma 4). -/
theorem AdvConstructs.static {Z' : Set (Set ι)} (hZ : Prog.DownClosed (· ∈ Z'))
    (h : AdvConstructs (AdvModel.Adaptive ℓ Z') ℓ RW F βR βF σ εa εs) :
    AdvConstructs (AdvModel.Static ℓ Z') ℓ RW F βR βF σ εa εs :=
  h.mono (AdvModel.static_le_adaptive ℓ hZ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- **UC-adaptive security implies CC-adaptive security** (HLM Lemma 7). The simulator for honest
set `X` forgets what `F X` leaks beyond `F` (`forget X`), then runs the UC simulator. -/
theorem UCAdaptiveConstructs.adaptive {Z' : Set (Set ι)} {ER₀ EF₀ : Interface C}
    {RW : Converter Interface.empty (HF ⊕ᵢ ER₀)} {F₀ : Converter Interface.empty (HF ⊕ᵢ EF₀)}
    {βR : Converter ER₀ Z} {βF : Converter EF₀ Z} {σ : Converter EF₀ ER₀} {εa : Err (HF ⊕ᵢ Z)}
    {εs : Err (HF ⊕ᵢ ER₀)} (h : UCAdaptiveConstructs ℓ Z' RW F₀ βR βF σ εa εs)
    (forget : ∀ X, Converter (EF X) EF₀) (hF : ∀ X, (F X).comp (Converter.parR HF (forget X)) ≈ F₀) :
    AdvConstructs (AdvModel.Adaptive ℓ Z') ℓ (fun _ => RW) F (fun _ => βR)
      (fun X => (forget X).comp βF) (fun X => (forget X).comp σ) (fun _ => εa) (fun _ => εs) := by
  rintro _ ⟨X, rfl⟩
  have e : ∀ {E : Interface C} (γ : Converter EF₀ E),
      ((F X).comp (Converter.parR HF ((forget X).comp γ))).q = (F₀.comp (Converter.parR HF γ)).q :=
    fun γ => by
      have := Converter.q_eq_q.2 (hF X)
      simp only [Converter.q_comp, Converter.q_parR] at this ⊢
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, this]
  exact ⟨fun D hD => dist_le_of_q (h.availability D hD) rfl (e βF),
    fun D hD => dist_le_of_q (h.security D (Prog.Within.mono (fun t ht => ht.2) (fun t ht => ht.2) _ _ hD))
      (e σ) rfl⟩

/-- **Without corruption ports, an adaptive construction is a family of constructions.** -/
theorem advConstructs_noCorruption {Z' : Set (Set ι)} (h0 : ∅ ∈ Z') :
    AdvConstructs (AdvModel.Adaptive (fun _ => none) Z') (fun _ => none) RW F βR βF σ εa εs ↔
      ∀ X, Constructs (RW X) (Converter.id HF) (F X) (βR X) (βF X) (σ X) (εa X) (εs X) := by
  have all : ∀ {E : Interface C} (G : Set ι → Prop), G ∅ →
      Set.univ ⊆ respecting (H := HF) (fun _ => none) G E := fun G hG D _ =>
    Prog.within_none (by rintro (j | j) <;> rfl) _ _ hG hG
  refine ⟨fun h X => ?_, fun h => ?_⟩
  · exact (h _ ⟨X, rfl⟩).mono (all _ rfl) (all _ ⟨Set.empty_disjoint _, h0⟩)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  · rintro _ ⟨X, rfl⟩
    exact (h X).mono (Set.subset_univ _) (Set.subset_univ _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end models

/-! ## Composition of adaptive constructions -/

section compose

section seq

variable {HS HU A Z Z' : Interface C} {ER ES EU : Set ι → Interface C} {ℓS : HS.Port → Option ι}
  {ℓU : HU.Port → Option ι} {Zs : Set (Set ι)} {ρ : Converter HS (HU ⊕ᵢ A)}
  {RW : ∀ X, Converter Interface.empty (HS ⊕ᵢ ER X)} {S : ∀ X, Converter Interface.empty (HS ⊕ᵢ ES X)}
  {U : ∀ X, Converter Interface.empty (HU ⊕ᵢ EU X)} {βR : ∀ X, Converter (ER X) Z}
  {βS : ∀ X, Converter (ES X) Z} {γ : Converter (A ⊕ᵢ Z) Z'} {βU : ∀ X, Converter (EU X) Z'}
  {σ : ∀ X, Converter (ES X) (ER X)} {τ : ∀ X, Converter (EU X) (A ⊕ᵢ ES X)}
  {ε₁a : Set ι → Err (HS ⊕ᵢ Z)} {ε₁s : ∀ X, Err (HS ⊕ᵢ ER X)} {ε₂a : Set ι → Err (HU ⊕ᵢ Z')}
  {ε₂s : ∀ X, Err (HU ⊕ᵢ (A ⊕ᵢ ES X))}

/-- **Sequential composition of CC-adaptive constructions** (HLM Lemma 3(1)). A corruptible protocol
`ρ`, transparent for corruption, run on the real world of a CC-adaptive construction of `S`, is
CC-adaptively secure as soon as `ρ` run on `S` is. The simulator for honest set `X` is
`τ X ; (A ◁ σ X)`; each error is evaluated at the absorbed distinguisher. -/
theorem AdvConstructs.seq (hZ : Prog.DownClosed (· ∈ Zs)) (hρ : ρ.Transparent ℓS (honestLabels ℓU A))
    (h₁ : AdvConstructs (AdvModel.Adaptive ℓS Zs) ℓS RW S βR βS σ ε₁a ε₁s)
    (h₂ : AdvConstructs (ER := fun X => A ⊕ᵢ ES X) (AdvModel.Adaptive ℓU Zs) ℓU
      (fun X => (S X).realWorld ρ) U (fun X => (Converter.parR A (βS X)).comp γ) βU τ ε₂a ε₂s) :
    AdvConstructs (ER := fun X => A ⊕ᵢ ER X) (AdvModel.Adaptive ℓU Zs) ℓU
      (fun X => (RW X).realWorld ρ) U (fun X => (Converter.parR A (βR X)).comp γ) βU
      (fun X => (τ X).comp (Converter.parR A (σ X)))
      (fun X D => ε₁a X (((ρ.act Z).comp (Converter.parR HU γ)).comp D) + ε₂a X D)
      (fun X D => ε₁s X ((ρ.act (ER X)).comp D) +
        ε₂s X ((Converter.parR HU (Converter.parR A (σ X))).comp D)) := by
  rintro _ ⟨X, rfl⟩
  refine ConstructsAgainst.seqC (h₁ _ ⟨X, rfl⟩) (h₂ _ ⟨X, rfl⟩) (fun D hD => ⟨?_, hD⟩)
    (fun D hD => ⟨?_, ?_⟩)
  · exact hD.comp (hρ.act.comp (Converter.Transparent.parR (Converter.transparent_none γ)))
      downClosed_empty
  · exact hD.comp hρ.act (downClosed_adaptive hZ)
  · exact hD.comp (Converter.Transparent.parR (Converter.transparent_none _))
      (downClosed_adaptive hZ)

end seq

variable {HF₁ HF₂ Z₁ Z₂ : Interface C} {ER₁ EF₁ ER₂ EF₂ : Set ι → Interface C}
  {ℓ₁ : HF₁.Port → Option ι} {ℓ₂ : HF₂.Port → Option ι} {Zs₁ Zs₂ : Set (Set ι)}
  {RW₁ : ∀ X, Converter Interface.empty (HF₁ ⊕ᵢ ER₁ X)} {F₁ : ∀ X, Converter Interface.empty (HF₁ ⊕ᵢ EF₁ X)}
  {RW₂ : ∀ X, Converter Interface.empty (HF₂ ⊕ᵢ ER₂ X)} {F₂ : ∀ X, Converter Interface.empty (HF₂ ⊕ᵢ EF₂ X)}
  {βR₁ : ∀ X, Converter (ER₁ X) Z₁} {βF₁ : ∀ X, Converter (EF₁ X) Z₁}
  {βR₂ : ∀ X, Converter (ER₂ X) Z₂} {βF₂ : ∀ X, Converter (EF₂ X) Z₂}
  {σ₁ : ∀ X, Converter (EF₁ X) (ER₁ X)} {σ₂ : ∀ X, Converter (EF₂ X) (ER₂ X)}
  {ε₁a : Set ι → Err (HF₁ ⊕ᵢ Z₁)} {ε₁s : ∀ X, Err (HF₁ ⊕ᵢ ER₁ X)}
  {ε₂a : Set ι → Err (HF₂ ⊕ᵢ Z₂)} {ε₂s : ∀ X, Err (HF₂ ⊕ᵢ ER₂ X)}

/-- **Parallel composition of CC-adaptive constructions** (ours: from HLM Lemma 3(1)–(2), lifting
each statement to the joint parties). Constructions with adversary structures `Z₁` and `Z₂` run side
by side against `Z₁ ∩ Z₂`; when each `Zᵢ` only constrains its own parties, this is the product
structure. The simulators run side by side; each error is evaluated with the other component's
world absorbed. -/
theorem AdvConstructs.par (hZ₁ : Prog.DownClosed (· ∈ Zs₁)) (hZ₂ : Prog.DownClosed (· ∈ Zs₂))
    (h₁ : AdvConstructs (AdvModel.Adaptive ℓ₁ Zs₁) ℓ₁ RW₁ F₁ βR₁ βF₁ σ₁ ε₁a ε₁s)
    (h₂ : AdvConstructs (AdvModel.Adaptive ℓ₂ Zs₂) ℓ₂ RW₂ F₂ βR₂ βF₂ σ₂ ε₂a ε₂s) :
    AdvConstructs (ER := fun X => ER₁ X ⊕ᵢ ER₂ X) (EF := fun X => EF₁ X ⊕ᵢ EF₂ X)
      (AdvModel.Adaptive (Sum.elim ℓ₁ ℓ₂) (Zs₁ ∩ Zs₂)) (Sum.elim ℓ₁ ℓ₂)
      (fun X => (RW₁ X).pair (RW₂ X)) (fun X => (F₁ X).pair (F₂ X))
      (fun X => (βR₁ X).par (βR₂ X)) (fun X => (βF₁ X).par (βF₂ X)) (fun X => (σ₁ X).par (σ₂ X))
      (fun X D => ε₁a X (((((RW₂ X).comp ((Converter.id HF₂).parL (ER₂ X))).comp
          (Converter.parR HF₂ (βR₂ X))).absorbR HF₁ Z₁).comp D) +
        ε₂a X ((((F₁ X).comp (Converter.parR HF₁ (βF₁ X))).absorbL HF₂ Z₂).comp D))
      (fun X D => ε₁s X ((((RW₂ X).comp ((Converter.id HF₂).parL (ER₂ X))).absorbR HF₁ (ER₁ X)).comp D) +
        ε₂s X ((((F₁ X).comp (Converter.parR HF₁ (σ₁ X))).absorbL HF₂ (ER₂ X)).comp D)) := by
  rintro _ ⟨X, rfl⟩
  have hZ : Prog.DownClosed (· ∈ Zs₁ ∩ Zs₂) := fun _ _ h ht => ⟨hZ₁ h ht.1, hZ₂ h ht.2⟩
  refine ConstructsAgainst.of_equiv (ConstructsAgainst.par (h₁ _ ⟨X, rfl⟩) (h₂ _ ⟨X, rfl⟩)
    (fun D hD => ⟨?_, ?_⟩) (fun D hD => ⟨?_, ?_⟩))
    Converter.id_par_id (Converter.Equiv.refl _)
  · exact hD.comp (transparent_absorbR ℓ₁ ℓ₂ _) downClosed_empty
  · exact hD.comp (transparent_absorbL ℓ₁ ℓ₂ _) downClosed_empty
  · exact Prog.Within.mono (fun t ht => ⟨ht.1, ht.2.1⟩) (fun t ht => ⟨ht.1, ht.2.1⟩) _ _
      (hD.comp (transparent_absorbR ℓ₁ ℓ₂ _) (downClosed_adaptive hZ))
  · exact Prog.Within.mono (fun t ht => ⟨ht.1, ht.2.2⟩) (fun t ht => ⟨ht.1, ht.2.2⟩) _ _
      (hD.comp (transparent_absorbL ℓ₁ ℓ₂ _) (downClosed_adaptive hZ))

/-- **Frame** (HLM Lemma 3(2)): a CC-adaptive construction stays valid beside an untouched resource
`W`, whose ports corrupt nobody. -/
theorem AdvConstructs.frame {H' E' : Interface C} (hZ : Prog.DownClosed (· ∈ Zs₁))
    (h : AdvConstructs (AdvModel.Adaptive ℓ₁ Zs₁) ℓ₁ RW₁ F₁ βR₁ βF₁ σ₁ ε₁a ε₁s)
    (W : Converter Interface.empty (H' ⊕ᵢ E')) (βW : Converter E' Z₂) :
    AdvConstructs (ER := fun X => ER₁ X ⊕ᵢ E') (EF := fun X => EF₁ X ⊕ᵢ E')
      (AdvModel.Adaptive (Sum.elim ℓ₁ fun _ => none) Zs₁) (Sum.elim ℓ₁ fun _ => none)
      (fun X => (RW₁ X).pair W) (fun X => (F₁ X).pair W)
      (fun X => (βR₁ X).par βW) (fun X => (βF₁ X).par βW) (fun X => (σ₁ X).par (Converter.id E'))
      (fun X D => ε₁a X ((((W.comp ((Converter.id H').parL E')).comp
          (Converter.parR H' βW)).absorbR HF₁ Z₁).comp D))
      (fun X D => ε₁s X (((W.comp ((Converter.id H').parL E')).absorbR HF₁ (ER₁ X)).comp D)) := by
  have hW : AdvConstructs (ER := fun _ => E') (EF := fun _ => E')
      (AdvModel.Adaptive (fun _ : H'.Port => (none : Option ι)) Set.univ) (fun _ => none)
      (fun _ => W) (fun _ => W) (fun _ => βW) (fun _ => βW) (fun _ => Converter.id E')
      (fun _ _ => 0) (fun _ _ => 0) := by
    rintro _ ⟨X, rfl⟩; exact ConstructsAgainst.refl _ _ W βW
  have := h.par (Zs₂ := Set.univ) hZ (fun _ _ _ _ => Set.mem_univ _) hW
  rw [Set.inter_univ] at this
  exact this.mono (fun p hp => ⟨p, hp, rfl, fun _ => subset_rfl⟩) (fun _ _ => by simp) (fun _ _ => by simp)

end compose

end AC
