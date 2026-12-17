module
public import BHPT.AtomDecompHdebit
public import BHPT.AtomDecompEligible

@[expose] public section

/-! Two endpoint tokens per actual request.  Indices use the ordered
request lists, *not* the original stock, and therefore survive parity
trimming and later regrouping of the ordinary template list. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase

variable {g : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}
    (C : Plans B)

abbrev Ticket := (i : Fin g) × Fin (C i).count
abbrev Tip := Ticket C × Bool

def tickets : List (Ticket C) :=
  (List.finRange g).flatMap fun i => (List.finRange (C i).count).map (Sigma.mk i)

def tipList : List (Tip C) :=
  (tickets C).flatMap fun t => [(t,false),(t,true)]

theorem ticket_nodup : (tickets C).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun _ _ ne eq => by cases eq; exact ne rfl)
      (List.nodup_finRange _)
  · exact (List.nodup_finRange g).imp (fun ne x hx y hy eq => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

theorem tip_mem (t : Tip C) : t∈tipList C := by
  obtain ⟨⟨i,a⟩,b⟩ := t
  have m : (⟨i,a⟩ : Ticket C)∈tickets C :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨_,m,by cases b <;> simp⟩

theorem tip_nodup : (tipList C).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun t _ => by simp,?_⟩
  apply (ticket_nodup C).imp
  intro q r ne x m y h e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m h
  rcases m with rfl|rfl <;> rcases h with rfl|rfl <;> exact ne (congrArg Prod.fst e)

theorem ticket_count : (tickets C).length=Series (fun i => (C i).count) := by
  simp only [tickets,List.length_flatMap,
    List.finRange,List.map_ofFn,Function.comp_def,Series,List.length_ofFn]

theorem tip_count : (tipList C).length=tipsDue C := by
  unfold tipList tipsDue
  rw [List.length_flatMap]
  change ((tickets C).map (fun _ => 2)).sum=_
  rw [DegreeLedger.sum_map_const,ticket_count]

def tipVertex (t : Tip C) : Fin (F t.1.1).order :=
  if t.2 then ((C _).request t.1.2).site (Fin.last ((C _).kind t.1.2).length)
  else ((C _).request t.1.2).site 0

def site (t : Tip C) : AtomDecomposition.Site F :=
  ⟨t.1.1,tipVertex C t⟩

theorem designated (t : Tip C) :
    Designated (C t.1.1) (tipVertex C t) := by
  refine ⟨t.1.2,?_⟩
  unfold tipVertex
  split
  · exact .inr rfl
  · exact .inl rfl

theorem site_iff {i} {x : Fin (F i).order} :
    Designated (C i) x ↔ ∃ t : Tip C,site C t=⟨i,x⟩ := by
  constructor
  · rintro ⟨a,rfl|rfl⟩
    · exact ⟨(⟨i,a⟩,false),rfl⟩
    · exact ⟨(⟨i,a⟩,true),rfl⟩
  · rintro ⟨t,e⟩
    cases e
    exact designated C t

theorem tipVertex_distinct (t : Ticket C) : tipVertex C (t,false)≠tipVertex C (t,true) := by
  intro e
  have a : (0 : Fin (((C _).kind t.2).length+1))=Fin.last ((C _).kind t.2).length :=
    ((C _).request t.2).inj e
  have b : 0=((C _).kind t.2).length := congrArg Fin.val a
  cases k : (C _).kind t.2 <;> rw [k] at b <;> contradiction

theorem site_injective {a b : Tip C} (e : site C a=site C b) : a=b := by
  obtain ⟨⟨i,x⟩,p⟩ := a
  obtain ⟨⟨j,y⟩,q⟩ := b
  have ij : i=j := congrArg Sigma.fst e
  subst j
  have f : tipVertex C (⟨i,x⟩,p)=tipVertex C (⟨i,y⟩,q) := eq_of_heq (Sigma.mk.inj e).2
  have xy : x=y := by
    apply unique_request (C i) (x:=tipVertex C (⟨i,y⟩,q))
    · cases p
      · exact .inl f
      · exact .inr f
    · cases q
      · exact .inl rfl
      · exact .inr rfl
  subst y
  cases p <;> cases q
  · rfl
  · exact False.elim (tipVertex_distinct C _ f)
  · exact False.elim (tipVertex_distinct C _ f.symm)
  · rfl

end BHPT.AtomPrep.Parity
