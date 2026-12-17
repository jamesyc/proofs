module
public import BHPT.SmallCorePartyMarch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}


namespace Party
variable {E : List (Edge (m+1+p))}
  {P : List (Z.Party t)}

abbrev Home (Z : Layout G F D n R δ β p qual) (i : Fin g)
    (ban : List (Fin (m+1+p))) (z : Fin (m+1+p)) : Prop :=
  (slot F m i∈excluded F m D ∧ z=activeHost p (slot F m i)) ∨
  (slot F m i∉excluded F m D ∧ z∈Z.dedicatedLabels ∧ z∉ban)

/-- Book the exact core edges, plus all as-yet-unpaid leaf tips, for
the same placement. This includes singleton cores. -/
theorem realize (input : SortedInput F n m) (i : Fin g)
    (pile : tall F n i=true→slot F m i∈excluded F m D)
    (lim : (F i).coreCount≤t) {z : Fin (m+1+p)} (first : Home Z i (ban P) z)
    {H : Graph (m+1+p)} (f : PartialEmbedding (F i).graph H (sites (F i)))
    (pivoted : f.image (pivot (F i))=z)
    (placed : ∀ u∈rest (F i), f.image u∈Z.dedicatedLabels ∧ f.image u∉ban P) :
    ∃ a : Z.Party t,a.i=i ∧ a.b.old=f.payment (fun _ => true) ∧
      ∀ y∈a.b.poses,y∈Z.dedicatedLabels→y∉ban P := by
  let b := branch i f
  have range (y) (ym : y∈b.poses) : (y∈Z.dedicatedLabels ∧ y∉ban P) ∨
      (slot F m i∈excluded F m D ∧ y=activeHost p (slot F m i)) := by
    rw [show b.poses=_ from live i f] at ym
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
    rcases List.mem_cons.mp um with ueq|uRest
    · rw [ueq,pivoted]
      exact first.elim .inr (fun h => .inl h.2)
    exact .inl (placed _ ((orderedForest_perm _ _ _).mem_iff.mp uRest))
  have seat (s : slot F m i∈excluded F m D) : f.image (pivot (F i))=activeHost p (slot F m i) :=
    pivoted.trans ((first.resolve_right (fun h => h.1 s)).2)
  have rich (h : tall F n i=true) : n≤10*(b.atTail (activeHost p (slot F m i))).length := by
    obtain ⟨u,um⟩ := (tall_iff _ _ _).mp h
    rw [←seat (pile h),show (b.atTail (f.image (pivot _))).length=_ from primary_mass i f]
    exact Nat.le_trans um (Nat.mul_le_mul_left _ (dominant _ u))
  have tips (y) (d : y∈Z.dedicatedLabels) : 2*(b.atTail y).length≤n := by
    by_cases hit : y=f.image (pivot (F i))
    · have no : tall F n i≠true := fun h => Z.dedicated_outside_primary d
        (List.mem_map.mpr ⟨_,pile h,(seat (pile h)).symm.trans hit.symm⟩)
      have bound : ¬n≤10*tipCount (F i) (pivot (F i)) :=
        fun h => no ((tall_iff _ _ _).mpr ⟨_,h⟩)
      rw [hit,show (b.atTail (f.image (pivot _))).length=_ from primary_mass i f]
      omega
    exact Nat.le_trans (half_mass i f hit) (input.bounded _)
  refine ⟨⟨i,b,rfl,rfl,unique _,fun y ym => (range y ym).imp_left And.left,?_,rich,
    Nat.le_trans (charge i f) lim,tips⟩,rfl,rfl,?_⟩
  · intro s
    exact List.mem_map.mpr ⟨_,plant _,seat s⟩
  intro y ym d
  rcases range y ym with f|⟨p,e⟩
  · exact f.2
  exact False.elim (Z.dedicated_outside_primary d (List.mem_map.mpr ⟨_,p,e.symm⟩))

theorem March.grow (A : March Z E P) (old : Inner Z E) (input : SortedInput F n m)
    (n0 : 0<n) (t0 : 0<t) (nd : (P.map Party.i).Nodup)
    (i : Fin g) (pile : tall F n i=true→slot F m i∈excluded F m D)
    (lim : (F i).coreCount≤t)
    (room : 2+5*t+101*P.length+Regular.width n R≤Z.dedicatedLabels.length) :
    ∃ a : Z.Party t,a.i=i ∧ Nonempty (March Z E (P++[a])) := by
  have bound := ban_bound P n0 t0 input
  have home : ∃ z,Home Z i (ban P) z := by
    by_cases s : slot F m i∈excluded F m D
    · exact ⟨_,.inl ⟨s,rfl⟩⟩
    have pos := maskForest_length (banned:=ban P) Z.dedicated_nodup
    obtain ⟨y,ym⟩ := List.exists_mem_of_length_pos
      (show 0<(maskForest Z.dedicatedLabels (ban P)).length by omega)
    exact ⟨_,.inr ⟨s,mem_maskForest.mp ym⟩⟩
  obtain ⟨z,first⟩ := home
  have zone : z∈primaryLabels F m p D ∨ z∈Z.dedicatedLabels :=
    first.imp (fun h => List.mem_map.mpr ⟨_,h.1,h.2.symm⟩) (fun h => h.2.1)
  have smallSize := small (F i)
  obtain ⟨f,fr,placed,run⟩ := A.stage.place_rooted Z z zone (F i) (pivot _) (rest _)
    (rest_nd _) (apart _) (ban P) (4*t) (by omega)
    (fun y h => A.before old input nd (h.elim (fun e => e.symm ▸ zone) .inr))
  obtain ⟨a,eq,paid,clean⟩ := realize input i pile lim first f fr placed
  exact ⟨a,eq,A.next a clean (by rw [paid];exact Classical.choice run)⟩

/-- All active partners, ordinary pairs and remaining extras, in
a single order. The earlier exceptional ledger is left intact. -/
theorem march_all (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (old : Inner Z E) (input : SortedInput F n m) (n0 : 0<n) (t0 : 0<t)
    (J : List (Fin g)) (nd : J.Nodup)
    (pile : ∀ i∈J,tall F n i=true→slot F m i∈excluded F m D)
    (lim : ∀ i∈J,(F i).coreCount≤t)
    (room : 2+5*t+101*J.length+Regular.width n R≤Z.dedicatedLabels.length) :
    ∃ P : List (Z.Party t),(P.map Party.i).Perm J ∧ Nonempty (March Z E P) := by
  induction J with
  | nil =>
    refine ⟨[],.rfl,⟨⟨?_,?_,?_⟩⟩⟩
    · simpa only [spent,List.flatMap_nil,List.append_nil] using run
    · intro y _
      exact Nat.zero_le _
    · intro y _
      simp [waiting,duty,bucket]
  | cons i J ih =>
    rw [List.length_cons] at room
    obtain ⟨P,eq,h⟩ := ih (List.nodup_cons.mp nd).2
      (fun j h => pile j (List.mem_cons_of_mem _ h)) (fun j h => lim j (List.mem_cons_of_mem _ h))
      (by omega)
    have len : P.length=J.length := by simpa only [List.length_map] using eq.length_eq
    obtain ⟨a,m,r⟩ := (Classical.choice h).grow old input n0 t0
      (eq.nodup_iff.mpr (List.nodup_cons.mp nd).2) i (pile _ List.mem_cons_self)
      (lim _ List.mem_cons_self) (by omega)
    refine ⟨P++[a],?_,r⟩
    rw [List.map_append,List.map_cons,List.map_nil,m]
    exact List.perm_append_comm.trans (eq.cons i)

end Party
end BHPT.SmallCore.Regular.Layout
