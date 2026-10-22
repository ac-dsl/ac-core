/-
# §5–7 Security: definitions

The definitions of the security layer, and nothing else; their theory is in the other files of
`AC/Security/`.

* **Resources side by side** (`pair`): honest ports with honest ports, adversarial with adversarial.
* **Security**, **availability**, **construction** (Defs 5.1–5.3), on raw converters, against a
  class of distinguishers (§6); `Constructs` is construction against all of them.
* **Party structures and local protocols** (§7).
* Resources as 1-cells of `coPara_S(SysQ C)`: the setting of the categorical reading of security
  (`AC/Security/Categorical.lean`).
* **Adaptive corruption** (§8), after Hirt–Liu-Zhang–Maurer, *Adaptive Security of Multi-Party
  Protocols, Revisited* (TCC 2021): corruption ports, corruptible protocols, adversary models, and
  CC-adaptive security (their Def 7), with static (Def 8) and UC-adaptive (Def 9) security.
-/
import AC.SysQ
import AC.CoPara.Defs

universe v u

namespace AC

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Resources side by side -/

section closed

variable [SymmetricCategory C] [Model C]
variable {H E H' E' : Interface C}

/-- **`[X, X']`**: two resources side by side, honest ports with honest ports, adversarial ports
with adversarial ports. -/
@[reducible] def Converter.pair (X : Converter Interface.empty (H ⊕ᵢ E))
    (X' : Converter Interface.empty (H' ⊕ᵢ E')) :
    Converter Interface.empty ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  (((Converter.relay (Relabel.leftUnitorInv Interface.empty)).comp (X.parL Interface.empty)).comp
    (Converter.parR (H ⊕ᵢ E) X')).comp (Converter.relay (Relabel.mid H E H' E'))

/-- The right component, absorbed: a converter that runs `W'` itself beside what it is attached
to. -/
@[reducible] def Converter.absorbR (W' : Converter Interface.empty (H' ⊕ᵢ E')) (H E : Interface C) :
    Converter (H ⊕ᵢ E) ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  ((Converter.relay (Relabel.rightUnitorInv (H ⊕ᵢ E))).comp (Converter.parR (H ⊕ᵢ E) W')).comp
    (Converter.relay (Relabel.mid H E H' E'))

/-- The left component, absorbed. -/
@[reducible] def Converter.absorbL (W : Converter Interface.empty (H ⊕ᵢ E)) (H' E' : Interface C) :
    Converter (H' ⊕ᵢ E') ((H ⊕ᵢ H') ⊕ᵢ (E ⊕ᵢ E')) :=
  ((Converter.relay (Relabel.leftUnitorInv (H' ⊕ᵢ E'))).comp (W.parL (H' ⊕ᵢ E'))).comp
    (Converter.relay (Relabel.mid H E H' E'))

/-! ## Security, availability, constructions -/

section

variable (P : Interface C)

/-- A **distinguisher** on `P`: a converter into the verdict interface. -/
abbrev Distinguisher := Converter P Interface.verdict

/-- An **error**: a bound for each distinguisher. A computational step's error is the
advantage of an explicit reduction built from the distinguisher. -/
abbrev Err := Distinguisher P → ℝ

end

variable {HR ER HF EF Z : Interface C}

/-- **Security** (Def 5.1) against the class `𝒟`: the simulator `σ` makes the ideal world
`F ; (HF ◁ σ)` and the real world `R ; (π ▷ ER)` `ε(D)`-close for every distinguisher `D ∈ 𝒟`. -/
def Secure (𝒟 : Set (Distinguisher (HF ⊕ᵢ ER))) (R : Converter Interface.empty (HR ⊕ᵢ ER))
    (π : Converter HR HF) (F : Converter Interface.empty (HF ⊕ᵢ EF)) (σ : Converter EF ER)
    (ε : Err (HF ⊕ᵢ ER)) : Prop :=
  ∀ D ∈ 𝒟, dist D (F.comp (Converter.parR HF σ)) (R.comp (π.parL ER)) ≤ ε D

/-- **Availability** (Def 5.2) against the class `𝒟`: with nobody attacking — the adversarial ports
of both worlds blocked into `Z` — the real and the ideal world are ε-close. -/
def Available (𝒟 : Set (Distinguisher (HF ⊕ᵢ Z))) (R : Converter Interface.empty (HR ⊕ᵢ ER))
    (π : Converter HR HF) (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z)
    (βF : Converter EF Z) (ε : Err (HF ⊕ᵢ Z)) : Prop :=
  ∀ D ∈ 𝒟, dist D ((R.comp (π.parL ER)).comp (Converter.parR HF βR)) (F.comp (Converter.parR HF βF)) ≤
    ε D

/-- **Construction** (Def 5.3) against classes of distinguishers: `π` constructs `F` from `R`, with
simulator `σ` and blocking converters `βR`, `βF`, available against `𝒟a` within `εa` and secure
against `𝒟s` within `εs`. -/
structure ConstructsAgainst (𝒟a : Set (Distinguisher (HF ⊕ᵢ Z))) (𝒟s : Set (Distinguisher (HF ⊕ᵢ ER)))
    (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (σ : Converter EF ER) (εa : Err (HF ⊕ᵢ Z)) (εs : Err (HF ⊕ᵢ ER)) : Prop where
  availability : Available 𝒟a R π F βR βF εa
  security : Secure 𝒟s R π F σ εs

/-- **Construction** against every distinguisher. -/
abbrev Constructs (R : Converter Interface.empty (HR ⊕ᵢ ER)) (π : Converter HR HF)
    (F : Converter Interface.empty (HF ⊕ᵢ EF)) (βR : Converter ER Z) (βF : Converter EF Z)
    (σ : Converter EF ER) (εa : Err (HF ⊕ᵢ Z)) (εs : Err (HF ⊕ᵢ ER)) : Prop :=
  ConstructsAgainst Set.univ Set.univ R π F βR βF σ εa εs

end closed

/-! ## Parties and local protocols -/

/-- A **party structure**: a binary tree whose leaves are the parties. -/
inductive Parties where
  | one : Parties
  | both (p q : Parties) : Parties

/-- The parties of a party structure. -/
@[reducible] def Parties.Party : Parties → Type
  | .one => Unit
  | .both p q => p.Party ⊕ q.Party

section closed

variable [SymmetricCategory C] [Model C]

/-- The honest interface of a party structure: each party's interface, side by side. -/
@[reducible] def Parties.iface : (p : Parties) → (p.Party → Interface C) → Interface C
  | .one, H => H ()
  | .both p q, H => p.iface (fun i => H (.inl i)) ⊕ᵢ q.iface (fun i => H (.inr i))

/-- **The converter of a local protocol**: one converter per party, side by side. -/
@[reducible] def Parties.tensor : (p : Parties) → {H H' : p.Party → Interface C} →
    (∀ i, Converter (H i) (H' i)) → Converter (p.iface H) (p.iface H')
  | .one, _, _, π => π ()
  | .both p q, _, _, π => (p.tensor fun i => π (.inl i)).par (q.tensor fun i => π (.inr i))

end closed

/-! ## The categorical setting -/

section closed

variable [SymmetricCategory C] [Model C] {P Q : Interface C}

/-- `SysQ C` is observational: its verdict object is `𝕍`, and `obs` descends to classes. -/
noncomputable instance : Observational (SysQ C) where
  V := (Interface.verdict (C := C)).q
  obs := Quotient.lift (fun W => obs W) (fun _ _ h => obs_congr h)

variable {S : MorphismProperty (SysQ C)} [Admissible S]

/-- The state `𝟙 = ∅` of coPara over `SysQ C`. -/
abbrev CoPara.unit : CoPara S := CoPara.of (𝟙_ (SysQ C))

/-- A resource with honest interface `H` and adversarial interface `E`, as a 1-cell `∅ ⟶ H` of
`coPara_S(SysQ C)` with coparameter `E`. -/
def Resource.bar {H E : Interface C} (R : Converter Interface.empty (H ⊕ᵢ E)) :
    (CoPara.unit : CoPara S) ⟶ CoPara.of H.q := ⟨E.q, R.q⟩

end closed

/-! ## Adaptive corruption (§8)

We follow Hirt–Liu-Zhang–Maurer (TCC 2021, "HLM"), §3–4.

* **Corruption ports.** Some honest-side ports are *corruption ports*, labelled by the party they
  corrupt (`ℓ : Port → Option ι`). They form HLM's free interface `W`: the environment — the
  distinguisher — corrupts party `i` by asking a port labelled `i`. Protocols pass them on
  (`Transparent`); simulators never see them, as they sit on the adversarial side.
* **Corruptible protocols** `ρ : HT ⟶ HU ⊕ A` are coPara 1-cells: `A` is the adversary's access to
  the corrupted parties' engines, which the core leaves unconstrained (passive, active, …). Their real
  world is `realWorld`, HLM's protocol engines as resources.
* **Until a corruption.** HLM ask a simulator for the honest set `X` to work until some party of `X`
  is corrupted or the corrupted set leaves the adversary structure `Z`. Corruptions are triggered by
  the distinguisher, so this is security against the distinguishers that never do either
  (`Respects`); `AC/Security/Halting.lean` proves the two readings agree.
* An **adversary model** is a set of pairs (honest set `X`, class of distinguishers); a construction
  against a model is one `ConstructsAgainst` per pair. `Adaptive` is HLM Def 7, `Static` HLM Def 8,
  and `UCAdaptiveConstructs` HLM Def 9. Availability is required with nobody corrupted (`Honest`): in
  AC it is the guarantee when nobody attacks.
-/

section corruption

variable [SymmetricCategory C] [Model C] {ι : Type} {P Q : Interface C}

/-- The parties a port corrupts: `{i}` for a corruption port of party `i`, `∅` otherwise. -/
def lab (ℓ : P.Port → Option ι) (i : P.Port) : Set ι := {a | ℓ i = some a}

/-- `p.Within ℓ step final s`: along every path of `p`, starting with the parties `s` already
corrupted, the set of corrupted parties satisfies `step` after every question, and `final` at the
end. -/
def Prog.Within (ℓ : P.Port → Option ι) (step final : Set ι → Prop) :
    Set ι → {A B : C} → Prog P A B → Prop
  | s, _, _, .ret _ => final s
  | s, _, _, .call i _ _ k => step (s ∪ lab ℓ i) ∧ Prog.Within ℓ step final (s ∪ lab ℓ i) k
  | s, _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k => ∀ x, Prog.Within ℓ step final s (k x)

/-- A distinguisher **respects** `good` when every corruption pattern it can produce does, at every
step. -/
def Converter.Respects (ℓ : P.Port → Option ι) (good : Set ι → Prop)
    (D : Converter P Interface.verdict) : Prop :=
  (D.answer ()).Within ℓ good good ∅

/-- A converter is **transparent** for corruption: answering an outside port it asks inside
corruption ports only of the party that outside port corrupts. -/
def Converter.Transparent (ℓP : P.Port → Option ι) (ℓQ : Q.Port → Option ι)
    (α : Converter P Q) : Prop :=
  ∀ j, (α.answer j).Within ℓP (· ⊆ lab ℓQ j) (· ⊆ lab ℓQ j) ∅

/-- Static corruption, for programs: the parties `Z₀` are corrupted, each once, before any other
question; afterwards nobody is. -/
def Prog.Upfront (ℓ : P.Port → Option ι) : Set ι → {A B : C} → Prog P A B → Prop
  | Z₀, _, _, .ret _ => Z₀ = ∅
  | Z₀, _, _, .call i _ _ k =>
      match ℓ i with
      | some a => a ∈ Z₀ ∧ Prog.Upfront ℓ (Z₀ \ {a}) k
      | none => Z₀ = ∅ ∧ k.Within ℓ (· = ∅) (· = ∅) ∅
  | Z₀, _, _, @Prog.case _ _ _ _ _ _ _ _ _ _ _ k => ∀ x, Prog.Upfront ℓ Z₀ (k x)

/-- The corruption labels of `H ⊕ E`: those of `H`; the adversarial side has none. -/
abbrev honestLabels {H : Interface C} (ℓ : H.Port → Option ι) (E : Interface C) :
    (H ⊕ᵢ E).Port → Option ι :=
  Sum.elim ℓ fun _ => none

/-- A class of distinguishers on `H ⊕ E`, for every adversarial interface `E`. -/
abbrev DClass (H : Interface C) := ∀ E : Interface C, Set (Distinguisher (H ⊕ᵢ E))

/-- The distinguishers whose corruptions respect `good`. -/
def respecting {H : Interface C} (ℓ : H.Port → Option ι) (good : Set ι → Prop) : DClass H :=
  fun E => {D | D.Respects (honestLabels ℓ E) good}

/-- An **adversary model**: pairs of a set `X` of parties guaranteed honest and the class of
distinguishers the guarantee holds against. -/
abbrev AdvModel (ι : Type) (H : Interface C) := Set (Set ι × DClass H)

/-- **CC-adaptive** (HLM Def 7): for every `X`, against the distinguishers that never corrupt a party
of `X` and keep the corrupted set in the adversary structure `Z`. -/
def AdvModel.Adaptive {H : Interface C} (ℓ : H.Port → Option ι) (Z : Set (Set ι)) : AdvModel ι H :=
  {p | ∃ X : Set ι, p = (X, respecting ℓ fun t => Disjoint t X ∧ t ∈ Z)}

/-- **Static** (HLM Def 8): for every `Z₀ ∈ Z`, the parties of `Z₀` corrupted before anything else,
the others honest. -/
def AdvModel.Static {H : Interface C} (ℓ : H.Port → Option ι) (Z : Set (Set ι)) : AdvModel ι H :=
  {p | ∃ Z₀ ∈ Z, p = (Z₀ᶜ, fun E => {D | (D.answer ()).Upfront (honestLabels ℓ E) Z₀})}

/-- **Nobody corrupted.** -/
def AdvModel.Honest {H : Interface C} (ℓ : H.Port → Option ι) : AdvModel ι H :=
  {(Set.univ, respecting ℓ (· = ∅))}

/-- `𝔄 ≤ 𝔄'`: every guarantee of `𝔄` is one of `𝔄'`, against fewer distinguishers. -/
def AdvModel.le {H : Interface C} (𝔄 𝔄' : AdvModel ι H) : Prop :=
  ∀ p ∈ 𝔄, ∃ q ∈ 𝔄', q.1 = p.1 ∧ ∀ E, p.2 E ⊆ q.2 E

/-- `𝔄` **restricted to the class `𝒟`**: every guarantee, against only the distinguishers of `𝒟` —
the efficient ones, say. -/
def AdvModel.restrict {H : Interface C} (𝔄 : AdvModel ι H) (𝒟 : DClass H) : AdvModel ι H :=
  {p | ∃ q ∈ 𝔄, p = (q.1, fun E => q.2 E ∩ 𝒟 E)}

end corruption

section closed

variable [SymmetricCategory C] [Model C] {ι : Type}

/-- A corruptible protocol `ρ : HT ⟶ HU ⊕ A` **acting beside** adversarial ports `E`: `ρ` on the
honest ports, its adversarial ports `A` joining `E`. -/
def Converter.act {HT HU A : Interface C} (ρ : Converter HT (HU ⊕ᵢ A)) (E : Interface C) :
    Converter (HT ⊕ᵢ E) (HU ⊕ᵢ (A ⊕ᵢ E)) :=
  (ρ.parL E).comp (Converter.relay (Relabel.assoc HU A E))

/-- **The real world of a corruptible protocol** `ρ` on `R` — the coPara composite `R̄ ≫ ρ̄`. -/
def Converter.realWorld {HT ER HU A : Interface C} (R : Converter Interface.empty (HT ⊕ᵢ ER))
    (ρ : Converter HT (HU ⊕ᵢ A)) : Converter Interface.empty (HU ⊕ᵢ (A ⊕ᵢ ER)) :=
  R.comp (ρ.act ER)

variable {HF Z : Interface C} {ER EF : Set ι → Interface C}

/-- **Construction against an adversary model**, available against the class `𝒟a`. For every
guarantee `(X, 𝒟)` of the model, the real world `RW X` constructs the ideal `F X` with simulator
`σ X`, securely against `𝒟` and available against `𝒟a`. Everything is indexed by `X`: the ideal
`F X` is what the simulator for honest set `X` may see (HLM fn. 5), and in a composite the real
world depends on it too. -/
def AdvConstructsAgainst (𝒟a : Set (Distinguisher (HF ⊕ᵢ Z))) (𝔄 : AdvModel ι HF)
    (RW : ∀ X, Converter Interface.empty (HF ⊕ᵢ ER X)) (F : ∀ X, Converter Interface.empty (HF ⊕ᵢ EF X))
    (βR : ∀ X, Converter (ER X) Z) (βF : ∀ X, Converter (EF X) Z) (σ : ∀ X, Converter (EF X) (ER X))
    (εa : Set ι → Err (HF ⊕ᵢ Z)) (εs : ∀ X, Err (HF ⊕ᵢ ER X)) : Prop :=
  ∀ p ∈ 𝔄, ConstructsAgainst 𝒟a (p.2 (ER p.1)) (RW p.1) (Converter.id HF)
    (F p.1) (βR p.1) (βF p.1) (σ p.1) (εa p.1) (εs p.1)

/-- **Construction against an adversary model**, available with nobody corrupted (HLM): against
every distinguisher that corrupts no party. Against a class `𝒟` only — efficient distinguishers —
it is `AdvConstructsAgainst (respecting ℓ (· = ∅) Z ∩ 𝒟 Z) (𝔄.restrict 𝒟)`
(`AdvConstructs.restrict`). -/
def AdvConstructs (𝔄 : AdvModel ι HF) (ℓ : HF.Port → Option ι)
    (RW : ∀ X, Converter Interface.empty (HF ⊕ᵢ ER X)) (F : ∀ X, Converter Interface.empty (HF ⊕ᵢ EF X))
    (βR : ∀ X, Converter (ER X) Z) (βF : ∀ X, Converter (EF X) Z) (σ : ∀ X, Converter (EF X) (ER X))
    (εa : Set ι → Err (HF ⊕ᵢ Z)) (εs : ∀ X, Err (HF ⊕ᵢ ER X)) : Prop :=
  AdvConstructsAgainst (respecting ℓ (· = ∅) Z) 𝔄 RW F βR βF σ εa εs

/-- **UC-adaptive security** (HLM Def 9): one simulator for every corruption pattern within `Z`. -/
def UCAdaptiveConstructs {ER EF : Interface C} (ℓ : HF.Port → Option ι) (Z' : Set (Set ι))
    (RW : Converter Interface.empty (HF ⊕ᵢ ER)) (F : Converter Interface.empty (HF ⊕ᵢ EF))
    (βR : Converter ER Z) (βF : Converter EF Z) (σ : Converter EF ER)
    (εa : Err (HF ⊕ᵢ Z)) (εs : Err (HF ⊕ᵢ ER)) : Prop :=
  ConstructsAgainst (respecting ℓ (· = ∅) Z) (respecting ℓ (· ∈ Z') ER) RW (Converter.id HF) F βR βF σ
    εa εs

end closed

end AC
