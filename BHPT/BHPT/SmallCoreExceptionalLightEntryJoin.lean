module
public import BHPT.SmallCoreExceptionalLightEnteredNative
public import BHPT.SmallCoreExceptionalLightMissing
public import BHPT.SmallCoreExceptionalLightLoad

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light.Tape
open SafePairs
variable {Event Final : Type} {wk k : Nat}

inductive Linked : List (Entry Event wk)→List Event→Prop where
  | nil : Linked [] []
  | cons {e : Entry Event wk} {a : Event} {E : List (Entry Event wk)} {A : List Event}
      (key : ∃ x : {x // x∈e.keys},e.event x=a) (rest : Linked E A) : Linked (e::E) (a::A)

/-- Each charged event corresponds one-to-one to its actual entered
conditional menu, with the precise positive branch key. -/
theorem entered_and_paid (T : Tape Event Final wk k) (tr : List (Fin wk)) (es : List Event)
    (A : Final) (h : T.read tr=some (es,A)) :
    Linked (T.entries tr) es := by
  induction T generalizing tr es with
  | finish last =>
    cases tr with
    | nil =>
      simp only [read,Option.some.injEq,Prod.mk.injEq] at h
      rw [←h.1]
      exact .nil
    | cons a path => contradiction
  | @draw k X pos nd ev next ih =>
    cases tr with
    | nil => contradiction
    | cons a path =>
      by_cases live : a∈X
      · simp only [read,dite_eq_left live] at h
        cases exactTail : (next ⟨a,live⟩).read path with
        | none => simp only [exactTail,Option.map_none,reduceCtorEq] at h
        | some u =>
          obtain ⟨q,last⟩ := u
          simp only [exactTail,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          simp only [entries,dite_eq_left live]
          exact .cons ⟨⟨a,live⟩,rfl⟩ (ih ⟨a,live⟩ path q exactTail)
      · simp [read,live] at h
end BHPT.SmallCore.ExceptionalSelected.Light.Tape

namespace BHPT.SmallCore.ExceptionalSelected.Light.NativeEntry
open Assisted DiffuseOwner SafePairs BlockEligibility.Weighted
variable {T : Tree} {H : Graph w} {e : Tape.Entry (NamedEvent T w) w}
  {Q qBan : List (Fin w)} {cell : Fin T.order→List (Fin w)} {floor : Nat}
  {sel aux final : List (Fin T.order)} {last : PartialEmbedding T.graph H final}
  (E : NativeEntry e Q qBan cell floor sel aux final last)

theorem load_center (x : Fin w) :
    e.center (fun z=>(if z.label=x then z.weight else 0:Nat))=
      if x∈e.keys then (tipCount T E.source:Rat)/(e.keys.length:Rat) else 0 := by
  unfold Tape.Entry.center
  have z : ∀ a : {a // a∈e.keys}, ((if (e.event a).label=x then (e.event a).weight else 0 : Nat):Rat)=
      if a.val=x then (tipCount T E.source:Rat) else 0 := by
    intro a
    rw [E.row a]
    by_cases h : a.val=x <;> simp [h]
  rw [Law.average_eq _ _ _ z]
  exact uniform_hit e.nd e.positive x _

theorem pair_center (x y : Fin w) (apart : x≠y) :
    e.center (fun z=>(increment z.before x y z.label z.weight:Rat))=
      if planted (siteBook E.placed sel aux) y then (if x∈e.keys then
        (tipCount T E.source:Rat)/(e.keys.length:Rat) else 0)
      else (if y∈e.keys then (load (siteBook E.placed sel aux) x:Rat)/(e.keys.length:Rat) else 0) := by
  unfold Tape.Entry.center
  rw [Law.average_eq _ _ _ (fun a=>by rw [E.row a])]
  exact uniform_pair e.nd e.positive (siteBook E.placed sel aux) x y (tipCount T E.source) apart

theorem resident_retained (y : Fin w) (old : planted (siteBook E.placed sel aux) y) :
    planted (siteBook last sel aux) y := by
  unfold planted siteBook at old ⊢
  rw [List.map_map] at old ⊢
  obtain ⟨u,um,hit⟩ := List.mem_map.mp old
  have m := List.mem_filter.mp um
  exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨E.retained m.1,m.2⟩,(E.same u m.1).trans hit⟩

theorem load_retained (nd : final.Nodup) (x : Fin w) :
    load (siteBook E.placed sel aux) x≤load (siteBook last sel aux) x := by
  rw [site_book_weight,site_book_weight]
  have sub : E.live.filter (fun u=>decide (u∈sel))⊆final.filter (fun u=>decide (u∈sel)) := by
    intro u um
    have a := List.mem_filter.mp um
    exact List.mem_filter.mpr ⟨E.retained a.1,a.2⟩
  have eq : mass (E.live.filter (fun u=>decide (u∈sel)))
      (fun u=>if E.placed.image u=x then tipCount T u else 0)=
    mass (E.live.filter (fun u=>decide (u∈sel)))
      (fun u=>if last.image u=x then tipCount T u else 0) := by
    unfold mass
    have t := List.map_congr_left (l:=E.live.filter (fun u=>decide (u∈sel)))
      (f:=fun u=>if E.placed.image u=x then tipCount T u else 0)
      (g:=fun u=>if last.image u=x then tipCount T u else 0)
      (fun u h=>by rw [E.same u (List.mem_filter.mp h).1])
    rw [t]
  rw [eq]
  exact Regular.Layout.SpreadMarch.mass_sub (E.nd.filter _) (nd.filter _) sub _

end BHPT.SmallCore.ExceptionalSelected.Light.NativeEntry
