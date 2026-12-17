module
public import BHPT.PathCaseFSelection
public import BHPT.PathCaseFStockFrom
public import BHPT.PathCaseFBalance

@[expose] public section

/-! Chronological F receipts on immutable original request IDs.
Each paid entry physically lives in E; the live graph is exactly
E minus previous edges. The within-guest interior test is on the
actual already occupied slots. -/

namespace BHPT.PathCase

structure FProgram (v g t : Nat) where
  guest : Fin t→Fin g
  ends : Fin t→Fin v×Fin v
  apart : ∀ i,(ends i).1≠(ends i).2
  free : Fin g→Fin v→Bool
  old_injective : ∀ i j, i≠j → guest i=guest j →
    ∀ x∈[(ends i).1,(ends i).2],x∉[(ends j).1,(ends j).2]
  ends_occupied : ∀ i,∀ x∈[(ends i).1,(ends i).2],free (guest i) x=false

namespace Run
variable {v : Nat} {G : Graph v} (R : Run G 11)

theorem visits_cases (x : Fin v) (h : R.visits x=true) :
    x=R.site 0 ∨ x=R.site 11 ∨ R.interior x := by
  obtain ⟨i,rfl⟩ := (R.visits_iff x).mp h
  by_cases f : i=0
  · exact .inl (congrArg R.site f)
  by_cases l : i=11
  · exact .inr (.inl (congrArg R.site l))
  have lo : 0<i.val := by
    by_cases q : i.val=0
    · exact False.elim (f (Fin.ext q))
    · omega
  have hi : i.val<11 := by
    by_cases q : i.val=11
    · exact False.elim (l (Fin.ext q))
    · have p := i.isLt; omega
  exact .inr (.inr ⟨i,lo,hi,rfl⟩)

end Run

namespace FProgram
open SmallCore
variable {v g t : Nat} {G : Graph v} (J : FProgram v g t)

structure Entry (G : Graph v) where
  id : Fin t
  trace : Run G 11
  direction :
    (trace.site 0=(J.ends id).1 ∧ trace.site 11=(J.ends id).2) ∨
    (trace.site 0=(J.ends id).2 ∧ trace.site 11=(J.ends id).1)
  beforeFree : ∀ x,trace.interior x → J.free (J.guest id) x=true

def Entry.route (A : J.Entry G) : FRoute G g :=
  ⟨J.guest A.id,11,A.trace⟩

def Entry.sites (A : J.Entry G) : List (Fin v) :=
  (List.finRange 12).map A.trace.site

theorem Entry.visits_sites (A : J.Entry G) (x : Fin v) :
    A.trace.visits x=true ↔ x∈A.sites := by
  rw [Run.visits_iff,Entry.sites,List.mem_map]
  simp

theorem Entry.anchor_mem (A : J.Entry G) (x : Fin v)
    (h : x=A.trace.site 0 ∨ x=A.trace.site 11) : x∈[(J.ends A.id).1,(J.ends A.id).2] := by
  rcases A.direction with k|k <;> rcases h with h|h
  · exact List.mem_cons.mpr (.inl (h.trans k.1))
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (h.trans k.2)))
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (h.trans k.1)))
  · exact List.mem_cons.mpr (.inl (h.trans k.2))

structure Prefix (G : Graph v) where
  paid : List (J.Entry G)
  originals : (paid.map Entry.id).Nodup
  noEdgeReuse : (FRoute.usage (paid.map (Entry.route J))).Nodup
  noGuestReuse : (paid.map (Entry.route J)).Pairwise FRoute.separate

namespace Prefix
variable {J}

def initial : J.Prefix G := ⟨[],by simp,by simp [FRoute.usage],by simp⟩

def paidEdges (P : J.Prefix G) : List (Edge v) :=
  FRoute.usage (P.paid.map (Entry.route J))

def current (P : J.Prefix G) : Graph v := GraphRemainder G P.paidEdges

def left (P : J.Prefix G) : List (Fin t) :=
  Hall.without (List.finRange t) (P.paid.map Entry.id)

def banned (P : J.Prefix G) (i : Fin g) : List (Fin v) :=
  (P.paid.filter fun a => J.guest a.id==i).flatMap (Entry.sites J)

@[simp] theorem current_sub (P : J.Prefix G) : P.current.edges⊆G.edges :=
  fun _ h => (Hall.mem_without.mp h).1

theorem paid_sub (P : J.Prefix G) : P.paidEdges⊆G.edges := by
  intro x hx
  unfold paidEdges FRoute.usage at hx
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
  exact r.run.edges_sub hx

theorem physical (P : J.Prefix G) : G.edges.Perm (P.current.edges++P.paidEdges) :=
  (List.perm_append_comm.trans (Hall.perm_without G.nodup P.noEdgeReuse P.paid_sub)).symm

theorem requestStock (P : J.Prefix G) :
    (P.left++P.paid.map Entry.id).Perm (List.finRange t) :=
  List.perm_append_comm.trans
    (Hall.perm_without (List.nodup_finRange _) P.originals (fun _ _ => List.mem_finRange _))

theorem length_ban (P : J.Prefix G) (i : Fin g) (C : Nat)
    (hg : ((List.finRange t).filter fun a => J.guest a==i).length≤C) :
    (P.banned i).length≤12*C := by
  let W := P.paid.filter fun a => J.guest a.id==i
  have d : (W.map Entry.id).Nodup := by
    have e : (W.map Entry.id).Sublist (P.paid.map Entry.id) := List.filter_sublist.map _
    exact e.nodup P.originals
  have sy : W.map Entry.id⊆(List.finRange t).filter (fun a => J.guest a==i) := by
    intro a m
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp h).2⟩
  have wl := Nat.le_trans (d.length_le_of_subset sy) hg
  rw [List.length_map] at wl
  have b := FSelection.length_flat_upper W (Entry.sites J) 12 (fun a _ => by simp [Entry.sites])
  exact Nat.le_trans b (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ wl)

theorem old_banned (P : J.Prefix G) (a : J.Entry G) (ha : a∈P.paid)
    {i : Fin g} (gi : J.guest a.id=i) {x : Fin v} (h : a.trace.visits x=true) :
    x∈P.banned i :=
  List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr gi⟩,(a.visits_sites J x).mp h⟩

def lift (P : J.Prefix G) {k : Nat} (R : Run P.current k) : Run G k := R.lift P.current_sub

theorem push_separate (P : J.Prefix G) (A : J.Entry G) (i : A.id∈P.left)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id)) :
    ∀ B∈P.paid,FRoute.separate (A.route J) (B.route J) := by
  intro B Bp y same a b
  have s : J.guest A.id=J.guest B.id := same
  have used := P.old_banned B Bp s.symm b
  have Avisit := A.trace.visits_cases y a
  rcases Avisit with H|H|H
  · have y := A.anchor_mem J y (.inl H)
    have Bvisit := B.trace.visits_cases _ b
    rcases Bvisit with Hb|Hb|Hb
    · exact J.old_injective A.id B.id (fun e =>
        (Hall.mem_without.mp i).2 (e.symm ▸ List.mem_map_of_mem Bp)) s _ y (B.anchor_mem J _ (.inl Hb))
    · exact J.old_injective A.id B.id (fun e =>
        (Hall.mem_without.mp i).2 (e.symm ▸ List.mem_map_of_mem Bp)) s _ y (B.anchor_mem J _ (.inr Hb))
    · have m := J.ends_occupied A.id _ y
      rw [s,B.beforeFree _ Hb] at m
      exact Bool.noConfusion m
  · have y := A.anchor_mem J y (.inr H)
    have Bvisit := B.trace.visits_cases _ b
    rcases Bvisit with Hb|Hb|Hb
    · exact J.old_injective A.id B.id (fun e =>
        (Hall.mem_without.mp i).2 (e.symm ▸ List.mem_map_of_mem Bp)) s _ y (B.anchor_mem J _ (.inl Hb))
    · exact J.old_injective A.id B.id (fun e =>
        (Hall.mem_without.mp i).2 (e.symm ▸ List.mem_map_of_mem Bp)) s _ y (B.anchor_mem J _ (.inr Hb))
    · have m := J.ends_occupied A.id _ y
      rw [s,B.beforeFree _ Hb] at m
      exact Bool.noConfusion m
  · exact avoid _ H used

/-- Register an actual run on the current graph. Its real original
ID is debited once and both physical/guest lists remain injective. -/
def push (P : J.Prefix G) (A : J.Entry G) (i : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id)) : J.Prefix G where
  paid := A::P.paid
  originals := List.nodup_cons.mpr ⟨(Hall.mem_without.mp i).2,P.originals⟩
  noEdgeReuse := by
    change (A.trace.edges++P.paidEdges).Nodup
    refine List.nodup_append.mpr ⟨A.trace.edges_distinct,P.noEdgeReuse,?_⟩
    intro x h y m e
    subst y
    exact (Hall.mem_without.mp (live h)).2 m
  noGuestReuse := by
    refine List.pairwise_cons.mpr ⟨?_,P.noGuestReuse⟩
    intro b h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact P.push_separate A i avoid a ha

theorem push_physical (P : J.Prefix G) (A : J.Entry G) (i : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id)) :
    P.current.edges.Perm ((P.push A i live avoid).current.edges++A.trace.edges) := by
  have q : (P.push A i live avoid).current.edges.Perm
      (GraphRemainder P.current A.trace.edges).edges := by
    apply (List.perm_ext_iff_of_nodup (P.push A i live avoid).current.nodup
      (GraphRemainder P.current A.trace.edges).nodup).mpr
    intro e
    change e∈Hall.without G.edges (A.trace.edges++P.paidEdges) ↔
      e∈Hall.without (Hall.without G.edges P.paidEdges) A.trace.edges
    simp only [Hall.mem_without,List.mem_append,not_or]
    grind
  exact (List.perm_append_comm.trans
    (Hall.perm_without P.current.nodup A.trace.edges_distinct live)).symm.trans (q.symm.append_right _)

theorem push_requests (P : J.Prefix G) (A : J.Entry G) (i : A.id∈P.left)
    (live : A.trace.edges⊆P.current.edges)
    (avoid : ∀ x,A.trace.interior x→x∉P.banned (J.guest A.id)) :
    (A.id::(P.push A i live avoid).left).Perm P.left := by
  let Q := P.push A i live avoid
  have nd : (A.id::Q.left).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,Hall.without_nodup (List.nodup_finRange _)⟩
    intro h
    exact (Hall.mem_without.mp h).2 (by simp [Q,push])
  apply (List.perm_ext_iff_of_nodup nd (Hall.without_nodup (List.nodup_finRange _))).mpr
  intro a
  change a∈A.id::Hall.without (List.finRange t) (A.id::P.paid.map Entry.id) ↔
    a∈Hall.without (List.finRange t) (P.paid.map Entry.id)
  simp only [Hall.mem_without,List.mem_finRange,true_and,List.mem_cons,not_or]
  have h := (Hall.mem_without.mp i).2
  grind

end Prefix
end FProgram
end BHPT.PathCase
