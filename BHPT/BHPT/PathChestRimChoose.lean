module
public import BHPT.PathChestRimController

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

theorem execute (w : Supply v Z ε g d k) (q : Cleared v D ε Y) (s : Split v)
    (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g)
    (reg : Regular v.E (domain v) v.I v.p d) (core : onCore (sites (domain v)) v.E)
    (hx : x ∈ sites v.O) {todo : List (Site b)}
    (h : calm v Y k (x::todo) R) :
    ∃ J, Weave (offer v Z R x) (wing Y v.I x true) (wing Y v.I x false) J ∧
      calm v Y k todo (R ++ J.map (middle x)) := by
  obtain ⟨B⟩ := q.options s a reg core rate g0 hx w.orders (legal Z R x)
    (fun _ hz => calm.limit w q s a rate hx h (r:=true) hz)
    (fun _ hz => calm.limit w q s a rate hx h (r:=false) hz)
  have simple := (List.nodup_append.mp s.simple).1
  have single : ∀ t ∈ monitors v, ∀ P ∈ B.rows.map (List.map (middle x)),
      P.countP (watch Y v.I t) ≤ 1 := by
    intro t _ P hp
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hp
    exact watch_single (B.legal _ hJ) simple _
  obtain ⟨U,hU,go⟩ := Monitor.choose h _ (by rw [List.length_map,B.width,stages]) single
    (fun t _ => rent_bound t B simple)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hU
  exact ⟨J,B.legal _ hJ,go⟩

def hinge (Y : ArcStock b) (x : Site b) := fan Y true x ++ fan Y false x

def pulses (x : Site b) (J : Stock (Fin b)) :=
  (J.map (fun z => leg x true z.1)) ++ (J.map (fun z => leg x false z.2))

theorem pulses_pay (x : Site b) (J : Stock (Fin b)) :
    Tiled (pulses x J ++ J.map (middle x)) := by
  induction J with
  | nil => exact Tiled.empty
  | cons e J ih =>
    have one : Tiled [leg x true e.1,leg x false e.2,middle x e] := by
      refine ⟨[⟨x,(x.1.next,e.1),(x.1.prev,e.2)⟩],?_⟩
      exact (List.Perm.swap _ _ []).cons _
    apply (one.add ih).perm
    simp only [pulses,List.map_cons,List.cons_append,List.append_assoc]
    have slide {α : Type} (x : α) (L K : List α) : (x::(L++K)).Perm (L++x::K) :=
      List.perm_append_comm_assoc [x] L K
    let A := J.map fun z => leg x true z.1
    let B := J.map fun z => leg x false z.2
    let C := J.map (middle x)
    let v := leg x false e.2
    let w := middle x e
    have shift : (w::(A++(B++C))).Perm (A++(B++w::C)) :=
      (slide w A (B++C)).trans ((slide w B C).append_left A)
    exact ((shift.cons v).trans (slide v A (B++w::C))).cons _

theorem pulses_hinge (q : Cleared v D ε Y) (s : Split v)
    (core : onCore (sites (domain v)) v.E) (hx : x ∈ sites v.O) {J : Stock (Fin b)}
    (p : Weave M (wing Y v.I x true) (wing Y v.I x false) J) :
    (pulses x J).Perm (hinge Y x) := by
  have l := (p.left.map (leg x true)).trans (q.complete s core hx true)
  have r := (p.right.map (leg x false)).trans (q.complete s core hx false)
  rw [List.map_map] at l r
  exact l.append r

end BHPT.PathCase.Engine.Clear
