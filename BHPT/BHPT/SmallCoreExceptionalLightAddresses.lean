module
public import BHPT.SmallCoreExceptionalLightNative
public import BHPT.SmallCoreAssistedAddresses

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner

/-- The original decoder's final map obeys the actual chosen native
addresses, not merely that some other embedding realizes its trace. -/
theorem read_addresses {T : Tree} {H : Graph w} {L : List (Fin T.order)}
    {f : PartialEmbedding T.graph H L} {steps : List (CoreMove T.order)}
    (R : CoreRun T H L f steps) (sel aux : List (Fin T.order))
    (Q W qBan wBan : List (Fin w)) (geom : R.addresses Q W qBan wBan)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (read : (CoreRun.lightTape sel aux R).read tr=some (es,out)) :
    (∀ x∈sampled steps,out.frame.image x∈Q ∧ out.frame.image x∉qBan) ∧
      ∀ x∈donorSites steps,out.frame.image x∈W ∧ out.frame.image x∉wBan := by
  induction R generalizing tr es with
  | finish => exact ⟨by simp [sampled],by simp [donorSites]⟩
  | @donor old f rest x a new free edge next ih =>
    let move := Placed.extend (rest:=rest) new free edge false
    change (((CoreRun.lightTape sel aux next).mapFinal move).read tr)=some (es,out) at read
    rw [Tape.map_read move (CoreRun.lightTape sel aux next) tr] at read
    cases eq : (CoreRun.lightTape sel aux next).read tr with
    | none => simp [eq] at read
    | some payload =>
      obtain ⟨events,fin⟩ := payload
      simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
      rcases read with ⟨rfl,rfl⟩
      have parts := ih geom.2 tr events fin eq
      refine ⟨parts.1,?_⟩
      intro y hm
      rcases List.mem_cons.mp hm with hy|hy
      · subst y
        have chosen := (fin.kept x List.mem_cons_self).trans (f.grow_self new free edge)
        change fin.frame.image x∈W ∧ fin.frame.image x∉wBan
        rw [chosen]
        exact geom.1
      · exact parts.2 y hy
  | @center old f rest x A new pos nd legal next ih =>
    cases tr with
    | nil => contradiction
    | cons a tail =>
      by_cases h : a∈A
      · let k : {x // x∈A} := ⟨a,h⟩
        let move := Placed.extend (rest:=rest) new (legal k).1 (legal k).2 true
        let ev : NamedEvent T w := ⟨x,a,tipCount T x,siteBook f sel aux⟩
        change (if h : a∈A then _ else none)=some (es,out) at read
        simp only [dite_eq_left h] at read
        change Option.map (fun (q : List (NamedEvent T w) × Placed f ((x,true)::rest)) => (ev::q.1,q.2))
          (((CoreRun.lightTape sel aux (next k)).mapFinal move).read tail)=some (es,out) at read
        rw [Tape.map_read move (CoreRun.lightTape sel aux (next k)) tail] at read
        cases eq : (CoreRun.lightTape sel aux (next k)).read tail with
        | none => simp [eq] at read
        | some payload =>
          obtain ⟨events,fin⟩ := payload
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
          rcases read with ⟨rfl,rfl⟩
          have parts := ih k (geom.2 k) tail events fin eq
          refine ⟨?_,parts.2⟩
          intro y hm
          rcases List.mem_cons.mp hm with hy|hy
          · subst y
            have chosen := (fin.kept x List.mem_cons_self).trans (f.grow_self new (legal k).1 (legal k).2)
            change fin.frame.image x∈Q ∧ fin.frame.image x∉qBan
            rw [chosen]
            exact mem_maskForest.mp (geom.1 k.property)
          · exact parts.1 y hy
      · simp [CoreRun.lightTape,Tape.read,h] at read

end BHPT.SmallCore.ExceptionalSelected.Light
