module
public import BHPT.SmallCoreExceptionalLightNative

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner
variable {T : Tree} {H : Graph w} {L : List (Fin T.order)} {f : PartialEmbedding T.graph H L}
  {x : Fin T.order} {a : Fin w}
  (new : x∉L) (free : a∉L.map f.image)
  (edge : ∀ y∈L,T.graph.Adj x y→H.Adj a (f.image y))

private theorem site_tail (sel aux : List (Fin T.order)) :
    ((L.filter (fun u=>decide (u∈sel∨u∈aux))).map
      (fun u=>((f.grow x a new free edge).image u, if u∈sel then tipCount T u else 0)))=
        siteBook f sel aux := by
  unfold siteBook
  apply List.map_congr_left
  intro u h
  rw [f.grow_old new free edge (List.mem_filter.mp h).1]

theorem siteBook_selected (sel aux : List (Fin T.order)) (h : x∈sel) :
    siteBook (f.grow x a new free edge) sel aux=(a,tipCount T x)::siteBook f sel aux := by
  unfold siteBook
  rw [List.filter_cons_of_pos (by simp [h]),List.map_cons,
      f.grow_self new free edge,ite_eq_left h]
  exact congrArg (List.cons (a,tipCount T x)) (site_tail new free edge sel aux)

theorem siteBook_donor (sel aux : List (Fin T.order)) (h : x∉sel) (ha : x∉aux) :
    siteBook (f.grow x a new free edge) sel aux=siteBook f sel aux := by
  unfold siteBook
  rw [List.filter_cons_of_neg (by simp [h,ha])]
  exact site_tail new free edge sel aux

theorem siteBook_extend {rest : List (CoreMove T.order)}
    (sel aux : List (Fin T.order)) (b : Bool) (out : Placed (f.grow x a new free edge) rest) :
    siteBook (out.extend new free edge b).frame sel aux=siteBook out.frame sel aux := by
  let pay := fun (S : List (Fin T.order)) =>
    (S.filter (fun u=>decide (u∈sel∨u∈aux))).map
      (fun u=>(out.frame.image u,if u∈sel then tipCount T u else 0))
  change pay (finalLive L ((x,b)::rest))=pay (finalLive (x::L) rest)
  exact congrArg pay (CoreRun.step_live_mono L x rest b).symm

/-- The generic ledger law telescopes on the actual original
images, skipping precisely the native donor steps. -/
theorem paid_sites {steps : List (CoreMove T.order)} (R : CoreRun T H L f steps)
    (sel aux : List (Fin T.order)) (V : Book w→Nat) (fee : NamedEvent T w→Nat)
    (localPay : ∀ book a u,V ((a,tipCount T u)::book)=
      fee ⟨u,a,tipCount T u,book⟩+V book)
    (tag : ∀ j∈steps,j.1∈sel ↔ j.2=true) (oldAux : aux⊆L)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (read : (CoreRun.lightTape sel aux R).read tr=some (es,out)) :
    mass es fee + V (siteBook f sel aux)=V (siteBook out.frame sel aux) := by
  induction R generalizing tr es with
  | finish =>
    cases tr with
    | nil =>
      simp only [CoreRun.lightTape,Tape.read,Option.some.injEq,Prod.mk.injEq] at read
      rcases read with ⟨rfl,rfl⟩
      exact Nat.zero_add _
    | cons a tail => contradiction
  | @donor old f rest x a new free edge next ih =>
    let move := Placed.extend (rest:=rest) new free edge false
    change (((CoreRun.lightTape sel aux next).mapFinal move).read tr)=some (es,out) at read
    rw [Tape.map_read move (CoreRun.lightTape sel aux next) tr] at read
    cases eq : (CoreRun.lightTape sel aux next).read tr with
    | none => simp [eq] at read
    | some p =>
      obtain ⟨events,fin⟩ := p
      simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
      rcases read with ⟨rfl,rfl⟩
      have notSel : x∉sel := fun h => Bool.noConfusion ((tag (x,false) List.mem_cons_self).mp h)
      have notAux : x∉aux := fun h=>new (oldAux h)
      have d := ih (fun j hm=>tag j (List.mem_cons_of_mem _ hm))
        (fun _ h=>List.mem_cons_of_mem _ (oldAux h)) tr events fin eq
      rw [siteBook_donor new free edge sel aux notSel notAux] at d
      exact d.trans (congrArg V (siteBook_extend new free edge sel aux false fin)).symm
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
        | some p =>
          obtain ⟨events,fin⟩ := p
          simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
          rcases read with ⟨rfl,rfl⟩
          have yes : x∈sel := (tag (x,true) List.mem_cons_self).mpr rfl
          have hd := ih k (fun j hm=>tag j (List.mem_cons_of_mem _ hm))
            (fun _ h=>List.mem_cons_of_mem _ (oldAux h)) tail events fin eq
          rw [siteBook_selected new (legal k).1 (legal k).2 sel aux yes, localPay] at hd
          change mass events fee+(fee ev+V (siteBook f sel aux))=V (siteBook fin.frame sel aux) at hd
          change fee ev+mass events fee+V (siteBook f sel aux)=V (siteBook (move fin).frame sel aux)
          rw [siteBook_extend new (legal k).1 (legal k).2 sel aux true fin]
          omega
      · simp [CoreRun.lightTape,Tape.read,h] at read

theorem paid_overlap {steps : List (CoreMove T.order)} (R : CoreRun T H L f steps)
    (sel aux : List (Fin T.order)) (x y : Fin w) (apart : x≠y)
    (tag : ∀ j∈steps,j.1∈sel ↔ j.2=true) (oldAux : aux⊆L)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (read : (CoreRun.lightTape sel aux R).read tr=some (es,out)) :
    mass es (fun e=>increment e.before x y e.label e.weight)+
        overlap (siteBook f sel aux) x y=overlap (siteBook out.frame sel aux) x y :=
  paid_sites R sel aux (fun book=>overlap book x y)
    (fun e=>increment e.before x y e.label e.weight)
    (fun book a u=>overlap_cons book x y a (tipCount T u) apart) tag oldAux tr es out read

theorem paid_load {steps : List (CoreMove T.order)} (R : CoreRun T H L f steps)
    (sel aux : List (Fin T.order)) (x : Fin w)
    (tag : ∀ j∈steps,j.1∈sel ↔ j.2=true) (oldAux : aux⊆L)
    (tr : List (Fin w)) (es : List (NamedEvent T w)) (out : Placed f steps)
    (read : (CoreRun.lightTape sel aux R).read tr=some (es,out)) :
    mass es (fun e=>if e.label=x then e.weight else 0)+load (siteBook f sel aux) x=
      load (siteBook out.frame sel aux) x :=
  paid_sites R sel aux (fun book=>load book x)
    (fun e=>if e.label=x then e.weight else 0)
    (fun book a u=>load_cons book x a (tipCount T u)) tag oldAux tr es out read

end BHPT.SmallCore.ExceptionalSelected.Light
