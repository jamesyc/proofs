module
public import BHPT.PathChestClearOuter

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

/-- The two endpoints required to pay one outer vertex. True is the
outgoing side, false the incoming side. -/
def wing (Y : ArcStock b) (I : List (Fin b)) (u : Site b) (r : Bool) :=
  I.filter (canSee Y (sector r u) [u])

def leg (u : Site b) (r : Bool) (x : Fin b) : Rim b :=
  if r then (u,(u.1.next,x)) else ((u.1.prev,x),u)

theorem leg_recover (u : Site b) (r : Bool) (x : Fin b) :
    source r (leg u r x) = u ∧ (source (!r) (leg u r x)).2 = x := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem leg_restore {e : Rim b} (o : ordered e) {r : Bool} (h : source r e = u) :
    leg u r (source (!r) e).2 = e := by
  rw [←h]
  cases r
  · change ((e.2.1.prev,e.1.2),e.2) = e
    rw [← o.1,Role.next_prev]
  · change (e.1,(e.1.1.next,e.2.2)) = e
    rw [o.1]

theorem wing_mem {r : Bool} {x : Fin b} (ok : Valid Y) :
    x ∈ wing Y I u r ↔ x ∈ I ∧ leg u r x ∈ Y := by
  simp only [wing,List.mem_filter,canSee,List.all_cons,List.all_nil,Bool.and_true]
  cases r
  · exact and_congr_right' (directed_link ok (x:=(u.1.prev,x)) (y:=u) u.1.prev_next)
  · rw [symm_link]
    exact and_congr_right' (directed_link ok (x:=u) (y:=(u.1.next,x)) rfl)

theorem wing_distinct (n : I.Nodup) (Y : ArcStock b) (u) (r) :
    ((wing Y I u r).map (leg u r)).Nodup := by
  apply nodup_key (n.filter _)
  intro x _ y _ eq
  have k := congrArg (fun e => (source (!r) e).2) eq
  exact (leg_recover u r x).2.symm.trans (k.trans (leg_recover u r y).2)

theorem Cleared.complete (q : Cleared v D ε Y) (s : Split v)
    (core : onCore (sites (domain v)) v.E) (hu : u ∈ sites v.O) (r : Bool) :
    ((wing Y v.I u r).map (leg u r)).Perm (fan Y r u) := by
  have d := wing_distinct (List.nodup_append.mp s.simple).1 Y u r
  apply (List.perm_ext_iff_of_nodup d (q.clean.filter _)).mpr
  intro e
  rw [List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨(wing_mem q.valid |>.mp hx).2,(leg_recover u r x).1⟩
  · rintro ⟨he,eq⟩
    have all := core e (residual_iff.mp (q.sub he)).1
    have k : (source (!r) e).2 ∈ v.I := by
      have a : (source (!r) e).2 ∈ v.I ++ v.O := by
        cases r
        · exact at_site.mp all.1
        · exact at_site.mp all.2
      rcases List.mem_append.mp a with hin | ho
      · exact hin
      · have h : (source r e).2 ∈ v.O := eq.symm ▸ at_site.mp hu
        exfalso; apply q.annulus e he
        cases r
        · exact ⟨ho,h⟩
        · exact ⟨h,ho⟩
    have back := leg_restore (q.valid e he) eq
    exact List.mem_map.mpr ⟨_,(wing_mem q.valid).mpr ⟨k,back.symm ▸ he⟩,back⟩

theorem fan_size (Y : ArcStock b) (u : Site b) (r : Bool) :
    (fan Y r u).length = (Y.map (source r)).count u := by
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  have eq : (· == u) ∘ source r = (fun e => decide (source r e = u)) := by
    funext e
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [eq]
  rfl

theorem Cleared.equal (q : Cleared v D ε Y) (s : Split v)
    (core : onCore (sites (domain v)) v.E) (hu : u ∈ sites v.O) :
    (wing Y v.I u true).length = (wing Y v.I u false).length := by
  have one (r) : (wing Y v.I u r).length = (Y.map (source r)).count u := by
    rw [←fan_size,←(q.complete s core hu r).length_eq,List.length_map]
  rw [one,one]
  exact (List.perm_iff_count.mp q.balanced) _

end BHPT.PathCase.Engine.Clear
