module
public import BHPT.SmallCoreExceptionalLightEntries
public import BHPT.SmallCoreExceptionalLightCellWalk
public import BHPT.SmallCoreExceptionalLightNative

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner
variable {T : Tree} {H : Graph w}

/-- A conditional menu remembers its true preceding original map,
the selected source name, and the fact that all its preceding
images are preserved in the completed branch. -/
structure NativeEntry (e : Tape.Entry (NamedEvent T w) w)
    (Q qBan : List (Fin w)) (cell : Fin T.order→List (Fin w)) (floor : Nat)
    (sel aux final : List (Fin T.order)) (last : PartialEmbedding T.graph H final) where
  source : Fin T.order
  live : List (Fin T.order)
  placed : PartialEmbedding T.graph H live
  nd : live.Nodup
  retained : live⊆final
  same : ∀ u∈live,last.image u=placed.image u
  row : ∀ a,e.event a=⟨source,a.val,tipCount T source,siteBook placed sel aux⟩
  menu : e.keys=(centerChoices placed source Q qBan).filter (fun y=>decide (y∈cell source))
  enough : floor≤e.keys.length

namespace CoreRun
variable {L : List (Fin T.order)} {f : PartialEmbedding T.graph H L}
    {steps : List (CoreMove T.order)}

theorem entered_original_with_trail
    (R : CoreRun T H L f steps) (sel aux : List (Fin T.order))
    (Q qBan : List (Fin w)) (cell : Fin T.order→List (Fin w)) (floor : Nat)
    (menu : cellExact Q qBan cell R) (stock : R.localStock Q floor) (fresh : L.Nodup)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (pay : (lightTape sel aux R).read tr=some (es,out)) :
    ∀ e∈(lightTape sel aux R).entries tr,
      ∃ K : NativeEntry e Q qBan cell floor sel aux (finalLive L steps) out.frame,
        ∃ first rest : List (CoreMove T.order),
          steps=first++(K.source,true)::rest ∧
          K.live=(first.reverse.map Prod.fst)++L := by
  induction R generalizing tr es with
  | finish =>
    intro e em
    change e∈[] at em
    exact False.elim (List.not_mem_nil em)
  | @donor old f rest x a new free edge next ih =>
    let move := Placed.extend (rest:=rest) new free edge false
    change (((lightTape sel aux next).mapFinal move).read tr)=some (es,out) at pay
    rw [Tape.map_read move (lightTape sel aux next) tr] at pay
    cases eq : (lightTape sel aux next).read tr with
    | none => simp [eq] at pay
    | some p =>
      obtain ⟨events,fin⟩ := p
      simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pay
      rcases pay with ⟨rfl,rfl⟩
      intro e hm
      change e∈((lightTape sel aux next).mapFinal move).entries tr at hm
      rw [Tape.entries_mapFinal] at hm
      obtain ⟨K,before,after,split,liveEq⟩ := ih menu stock (List.nodup_cons.mpr ⟨new,fresh⟩) tr events fin eq e hm
      have span := CoreRun.step_live_mono old x rest false
      have hm : K.live⊆finalLive old ((x,false)::rest) := span ▸ K.retained
      refine ⟨⟨K.source,K.live,K.placed,K.nd,hm,K.same,K.row,K.menu,K.enough⟩,
        (x,false)::before,after,congrArg (List.cons (x,false)) split,?_⟩
      simpa using liveEq
  | @center old f rest x A new pos nd legal next ih =>
    cases tr with
    | nil => contradiction
    | cons a path =>
      by_cases h : a∈A
      · let k : {x // x∈A} := ⟨a,h⟩
        let move := Placed.extend (rest:=rest) new (legal k).1 (legal k).2 true
        let mk := fun b : {x // x∈A} => (⟨x,b.val,tipCount T x,siteBook f sel aux⟩ : NamedEvent T w)
        change (if h : a∈A then _ else none)=some (es,out) at pay
        simp only [dite_eq_left h] at pay
        change Option.map (fun (q : List (NamedEvent T w) × Placed f ((x,true)::rest)) => (mk k::q.1,q.2))
          (((lightTape sel aux (next k)).mapFinal move).read path)=some (es,out) at pay
        rw [Tape.map_read move (lightTape sel aux (next k)) path] at pay
        cases eq : (lightTape sel aux (next k)).read path with
        | none => simp [eq] at pay
        | some p =>
          obtain ⟨events,fin⟩ := p
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pay
          rcases pay with ⟨rfl,rfl⟩
          intro e hm
          simp only [lightTape,Tape.entries,dite_eq_left h] at hm
          change e∈⟨A,pos,nd,mk⟩::((lightTape sel aux (next k)).mapFinal move).entries path at hm
          rw [Tape.entries_mapFinal] at hm
          rcases List.mem_cons.mp hm with rfl|late
          · exact ⟨⟨x,old,f,fresh,(fun _ z=>List.mem_append_right _ z),(move fin).kept,
              fun _=>rfl,menu.1,stock.1⟩,[],rest,rfl,rfl⟩
          · obtain ⟨K,before,after,split,liveEq⟩ := ih k (menu.2 k) (stock.2.2 k) (List.nodup_cons.mpr ⟨new,fresh⟩) path events fin eq e late
            have span := CoreRun.step_live_mono old x rest true
            have mapped : K.live⊆finalLive old ((x,true)::rest) := span ▸ K.retained
            refine ⟨⟨K.source,K.live,K.placed,K.nd,mapped,K.same,K.row,K.menu,K.enough⟩,
              (x,true)::before,after,congrArg (List.cons (x,true)) split,?_⟩
            simpa using liveEq
      · simp [lightTape,Tape.read,h] at pay

theorem entered_original
    (R : CoreRun T H L f steps) (sel aux : List (Fin T.order))
    (Q qBan : List (Fin w)) (cell : Fin T.order→List (Fin w)) (floor : Nat)
    (menu : cellExact Q qBan cell R) (stock : R.localStock Q floor) (fresh : L.Nodup)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (pay : (lightTape sel aux R).read tr=some (es,out)) :
    ∀ e∈(lightTape sel aux R).entries tr,
      Nonempty (NativeEntry e Q qBan cell floor sel aux (finalLive L steps) out.frame) ∧
      ∃ u∈sampled steps,∀ a,(e.event a).source=u := by
  intro e em
  obtain ⟨K,pre,post,trail,_⟩ := entered_original_with_trail R sel aux Q qBan cell floor
    menu stock fresh tr es out pay e em
  have mem : K.source∈sampled steps := by
    unfold sampled
    apply List.mem_map.mpr
    have atList : (K.source,true)∈pre++(K.source,true)::post := List.mem_append_right _ List.mem_cons_self
    have atStep : (K.source,true)∈steps := Eq.mpr (congrArg (fun t=> (K.source,true)∈t) trail) atList
    exact ⟨(K.source,true),List.mem_filter.mpr ⟨atStep,rfl⟩,rfl⟩
  exact ⟨⟨K⟩,K.source,mem,fun a=>congrArg NamedEvent.source (K.row a)⟩

end CoreRun
end BHPT.SmallCore.ExceptionalSelected.Light
