module
public import BHPT.AtomSkeletonRun

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

theorem roster_home_prepend (H A : List (HubPlacement v g)) (i j : Fin g) (x y : Fin v) :
    rosterHome (H++addSkeleton A i x) j y ↔ rosterHome (H++A) j y ∨ i=j ∧ x=y := by
  constructor
  · rintro ⟨h,m,hj,hy⟩
    rw [List.mem_append] at m
    rcases m with m|m
    · exact .inl ⟨h,List.mem_append_left _ m,hj,hy⟩
    · rcases List.mem_cons.mp m with e|m
      · subst h
        exact .inr ⟨hj,hy⟩
      · exact .inl ⟨h,List.mem_append_right _ m,hj,hy⟩
  · rintro (⟨h,m,hj,hy⟩|⟨hj,hy⟩)
    · rcases List.mem_append.mp m with m|m
      · exact ⟨h,List.mem_append_left _ m,hj,hy⟩
      · exact ⟨h,List.mem_append_right _ (List.mem_cons_of_mem _ m),hj,hy⟩
    · exact ⟨⟨i,x,0⟩,List.mem_append_right _ (List.mem_cons_self ..),hj,hy⟩

/-- A finite cycle certificate is specified by the old path that
would remain on removal of any given edge. No assumption that
the complete pre-existing hub roster has no short cycles is made. -/
def ShortPattern (E : List (Fin g×Fin v)) : Prop :=
  ∀ (R : Fin g→Fin v→Prop) (p : Fin g×Fin v),p∈E→
    (∀ q∈E,q≠p→R q.1 q.2)→Within (hubIncidence R) 7 (.inr p.1) (.inl p.2)

theorem short_pattern_cannot_use_insert {H A : List (HubPlacement v g)} {r cap : Nat}
    {ex : Fin g→Bool} {Z : List (Fin v)} {i : Fin g} {y : Fin v}
    {E : List (Fin g×Fin v)} (pattern : ShortPattern E)
    (pass : skeletonAllowed H A r cap ex Z i y=true)
    (filled : ∀ p∈E,rosterHome (H++addSkeleton A i y) p.1 p.2) :
    ∀ p∈E,rosterHome (H++A) p.1 p.2 := by
  intro p pe
  rcases (roster_home_prepend H A i p.1 y p.2).mp (filled p pe) with old|insert
  · exact old
  · have good (q) (qe : q∈E) (neq : q≠p) : rosterHome (H++A) q.1 q.2 := by
      rcases (roster_home_prepend H A i q.1 y q.2).mp (filled q qe) with old|same
      · exact old
      · exact False.elim (neq (Prod.ext (same.1.symm.trans insert.1) (same.2.symm.trans insert.2)))
    have h := pattern (rosterHome (H++A)) p pe good
    rw [←insert.1,←insert.2] at h
    exact False.elim ((allowed_skeleton_rules pass).2.2.2.1 h)

theorem SkeletonRun.short_pattern_is_old {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo A B} (run : SkeletonRun P todo A B)
    (E : List (Fin g×Fin v)) (pattern : ShortPattern E)
    (filled : ∀ p∈E,rosterHome (H++B) p.1 p.2) :
    ∀ p∈E,rosterHome (H++A) p.1 p.2 := by
  induction run with
  | nil => exact filled
  | cons _ pass _ ih => exact short_pattern_cannot_use_insert pattern pass (ih filled)

theorem short_pattern_4 (a b : Fin g) (x y : Fin v) (ab : a≠b) (xy : x≠y) :
    ShortPattern [(a,x),(b,x),(b,y),(a,y)] := by
  intro R p pm all
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl|rfl|rfl|rfl
  · refine ⟨[.inl y,.inr b,.inl x],⟨?_,?_,?_,rfl⟩,by simp⟩
    exact all (a,y) (by simp) (fun e => xy.symm (congrArg Prod.snd e))
    exact all (b,y) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
    exact all (b,x) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
  · refine ⟨[.inl y,.inr a,.inl x],⟨?_,?_,?_,rfl⟩,by simp⟩
    exact all (b,y) (by simp) (fun e => xy.symm (congrArg Prod.snd e))
    exact all (a,y) (by simp) (fun e => ab (congrArg Prod.fst e))
    exact all (a,x) (by simp) (fun e => ab (congrArg Prod.fst e))
  · refine ⟨[.inl x,.inr a,.inl y],⟨?_,?_,?_,rfl⟩,by simp⟩
    exact all (b,x) (by simp) (fun e => xy (congrArg Prod.snd e))
    exact all (a,x) (by simp) (fun e => ab (congrArg Prod.fst e))
    exact all (a,y) (by simp) (fun e => ab (congrArg Prod.fst e))
  · refine ⟨[.inl x,.inr b,.inl y],⟨?_,?_,?_,rfl⟩,by simp⟩
    exact all (a,x) (by simp) (fun e => xy (congrArg Prod.snd e))
    exact all (b,x) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
    exact all (b,y) (by simp) (fun e => ab.symm (congrArg Prod.fst e))

theorem short_pattern_6 (a b c : Fin g) (x y z : Fin v)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ShortPattern [(a,x),(b,x),(b,y),(c,y),(c,z),(a,z)] := by
  intro R p pm all
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pm
  rcases pm with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨[.inl z,.inr c,.inl y,.inr b,.inl x],⟨?_,?_,?_,?_,?_,rfl⟩,by simp⟩
    exact all (a,z) (by simp) (fun e => xz.symm (congrArg Prod.snd e))
    exact all (c,z) (by simp) (fun e => ac.symm (congrArg Prod.fst e))
    exact all (c,y) (by simp) (fun e => ac.symm (congrArg Prod.fst e))
    exact all (b,y) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
    exact all (b,x) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
  · refine ⟨[.inl y,.inr c,.inl z,.inr a,.inl x],⟨?_,?_,?_,?_,?_,rfl⟩,by simp⟩
    exact all (b,y) (by simp) (fun e => xy.symm (congrArg Prod.snd e))
    exact all (c,y) (by simp) (fun e => bc.symm (congrArg Prod.fst e))
    exact all (c,z) (by simp) (fun e => bc.symm (congrArg Prod.fst e))
    exact all (a,z) (by simp) (fun e => ab (congrArg Prod.fst e))
    exact all (a,x) (by simp) (fun e => ab (congrArg Prod.fst e))
  · refine ⟨[.inl x,.inr a,.inl z,.inr c,.inl y],⟨?_,?_,?_,?_,?_,rfl⟩,by simp⟩
    exact all (b,x) (by simp) (fun e => xy (congrArg Prod.snd e))
    exact all (a,x) (by simp) (fun e => ab (congrArg Prod.fst e))
    exact all (a,z) (by simp) (fun e => ab (congrArg Prod.fst e))
    exact all (c,z) (by simp) (fun e => bc.symm (congrArg Prod.fst e))
    exact all (c,y) (by simp) (fun e => bc.symm (congrArg Prod.fst e))
  · refine ⟨[.inl z,.inr a,.inl x,.inr b,.inl y],⟨?_,?_,?_,?_,?_,rfl⟩,by simp⟩
    exact all (c,z) (by simp) (fun e => yz.symm (congrArg Prod.snd e))
    exact all (a,z) (by simp) (fun e => ac (congrArg Prod.fst e))
    exact all (a,x) (by simp) (fun e => ac (congrArg Prod.fst e))
    exact all (b,x) (by simp) (fun e => bc (congrArg Prod.fst e))
    exact all (b,y) (by simp) (fun e => bc (congrArg Prod.fst e))
  · refine ⟨[.inl y,.inr b,.inl x,.inr a,.inl z],⟨?_,?_,?_,?_,?_,rfl⟩,by simp⟩
    exact all (c,y) (by simp) (fun e => yz (congrArg Prod.snd e))
    exact all (b,y) (by simp) (fun e => bc (congrArg Prod.fst e))
    exact all (b,x) (by simp) (fun e => bc (congrArg Prod.fst e))
    exact all (a,x) (by simp) (fun e => ac (congrArg Prod.fst e))
    exact all (a,z) (by simp) (fun e => ac (congrArg Prod.fst e))
  · refine ⟨[.inl x,.inr b,.inl y,.inr c,.inl z],⟨?_,?_,?_,?_,?_,rfl⟩,by simp⟩
    exact all (a,x) (by simp) (fun e => xz (congrArg Prod.snd e))
    exact all (b,x) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
    exact all (b,y) (by simp) (fun e => ab.symm (congrArg Prod.fst e))
    exact all (c,y) (by simp) (fun e => ac.symm (congrArg Prod.fst e))
    exact all (c,z) (by simp) (fun e => ac.symm (congrArg Prod.fst e))

end BHPT.AtomPrep.PinMerge
