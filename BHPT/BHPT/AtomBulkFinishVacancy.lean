module
public import BHPT.AtomBulkFinishPairs

@[expose] public section

/-! # Simultaneous products of actual vacancy indicators

After the deterministic pieces have been frozen, an index may be tested
against several of its physical and slot resources at once. Repeated
terms are allowed. Within a term there is one factor per *distinct*
site; rows with an occupied literal can be expanded by subtraction.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j d : Nat} {S : Fin j → AtomTemplate v g}

/-- A collection of sites on which backup changes have a common cap. -/
inductive BulkStar (v g : Nat) where
  | row (i : Fin g)
  | column (y : Fin v)
  | physical (y : Fin v)

def BulkStar.admits : BulkStar v g → BulkSite v g j → Prop
  | .row i,x => ∃ y : Fin v, x=freeSlotToken j i y
  | .column y,x => ∃ i : Fin g, x=freeSlotToken j i y
  | .physical y,x => ∃ e : Edge v,backupTouches e y=true ∧ x=physicalToken j e

structure BulkVacancy (S : Fin j → AtomTemplate v g) where
  terms : List (List (BulkSite v g j))
  cover : List (BulkStar v g)

namespace BulkVacancy
variable (W : BulkVacancy S)

structure Bound (d : Nat) : Prop where
  length : W.terms.length≤d*v
  stars : W.cover.length≤d
  shape : ∀ t∈W.terms,t.length≤d ∧ t.Nodup
  occurrences : ∀ x,count W.terms (fun t => decide (x∈t))≤d
  covered : ∀ t∈W.terms,∀ x∈t,∃ s∈W.cover,s.admits x

def sites : List (BulkSite v g j) :=
  (List.finRange (AtomResourceCount j v g)).filter fun x => decide (x∈W.terms.flatten)

theorem sites_nd : W.sites.Nodup := (List.nodup_finRange _).filter _

theorem width (h : W.Bound d) : W.sites.length ≤ d*d*v := by
  have A : W.sites ⊆ W.terms.flatten := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have B := flatMap_length_bound W.terms id d (fun t ht => (h.shape t ht).1)
  rw [List.flatMap_def,List.map_id] at B
  rw [Nat.mul_assoc,Nat.mul_comm d (d*v)]
  exact Nat.le_trans (W.sites_nd.length_le_of_subset A)
    (Nat.le_trans B (Nat.mul_le_mul_right d h.length))

def flag (P : List (AtomChoice S)) (x : BulkSite v g j) : Rat :=
  indicator (!(P.any fun a => decide (x∈a.2.footprint a.1)))

theorem flag_slot (P : List (AtomChoice S)) (i : Fin g) (y : Fin v) :
    flag P (freeSlotToken j i y)=
      indicator (!((P.flatMap AtomChoice.slots).contains (i,y))) := by
  have eq : (P.any fun a => decide (freeSlotToken j i y∈a.2.footprint a.1))=
      (P.flatMap AtomChoice.slots).contains (i,y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.mem_flatMap]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    rw [a.2.exact_guest_slot]
    rw [AtomChoice.slots,List.mem_map]
    constructor
    · exact fun p => ⟨y,p.2,Prod.ext p.1 rfl⟩
    · rintro ⟨z,m,h⟩
      exact ⟨(Prod.mk.inj h).1,(Prod.mk.inj h).2 ▸ m⟩
  rw [flag,eq]

theorem flag_edge (P : List (AtomChoice S)) (e : Edge v) :
    flag P (physicalToken j e)=
      indicator (!((P.flatMap AtomChoice.edges).contains e)) := by
  have eq : (P.any fun a => decide (physicalToken j e∈a.2.footprint a.1))=
      (P.flatMap AtomChoice.edges).contains e := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.mem_flatMap]
    exact exists_congr (fun a => and_congr_right (fun _ => a.2.exact_physical _ e))
  rw [flag,eq]

def score (q : BulkSite v g j→Rat) : Rat :=
  (W.terms.map fun t => (t.map q).prod).sum

def actual (P : List (AtomChoice S)) : Rat := W.score (flag P)

def mean (T : List (AtomChoice S)) (a : Fin T.length→Rat) : Rat :=
  W.score fun x => 1-rowStock (initial (atomChoiceHypergraph T)) x a

def vacancy (T : List (AtomChoice S)) (a : Fin T.length→Rat) (x : BulkSite v g j) :
    Factor (AtomResourceCount j v g) T.length :=
  initialiseFactor (atomChoiceHypergraph T) a (vacancyFactor x)

def test (T : List (AtomChoice S)) (a : Fin T.length→Rat) (W : BulkVacancy S) :
    ProductTest (AtomResourceCount j v g) T.length := W.terms.map (List.map (vacancy T a))

theorem degree (T : List (AtomChoice S)) (a : Fin T.length→Rat)
    (h : W.Bound d) (x : BulkSite v g j) : count (test T a W) (fun t => hasSite t x)≤d := by
  have eq : (fun t => hasSite t x) ∘ List.map (vacancy T a) =
      fun t => decide (x∈t) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [Function.comp_apply,hasSite,List.any_map]
    change (t.any fun y => decide (y=x))=true ↔ decide (x∈t)=true
    simp
  rw [test,count,List.filter_map,List.length_map,eq]
  exact h.occurrences x

theorem certificate (T : List (AtomChoice S)) (a : Fin T.length→Rat)
    (B : Nat) (dB : d≤B)
    (weights : ∀ f,0≤a f)
    (cap : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x a≤1)
    (L : List (BulkVacancy S)) (bound : ∀ W∈L,W.Bound d) :
    FractionalTests (atomChoiceHypergraph T) a B d 1 (BulkVacancy S) L (test T a) sites where
  boxed := by
    intro V _ t ht f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    let F : Factor (AtomResourceCount j v g) T.length := vacancyFactor x
    have base : Box F.base 1 := by change Box 1 1; constructor <;> decide
    have vals : ∀ e,Box (F.value e) 1 := fun _ => by change Box 0 1; constructor <;> decide
    exact ⟨base,observation_convex _ a F 1 base vals weights (cap x),vals⟩
  initial := by
    intro V _ t ht f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    rfl
  shape := by
    intro V hV t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have p := (bound V hV).shape _ hu
    rw [List.length_map,List.map_map,show Factor.site ∘ vacancy T a=id by rfl,List.map_id]
    exact ⟨Nat.le_trans p.1 dB,p.2⟩
  degree := fun V hV => V.degree T a (bound V hV)
  covers := by
    intro V _ t ht f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (List.mem_flatten.mpr ⟨u,hu,hx⟩)⟩
  nd := fun V _ => V.sites_nd

theorem read_actual (T : List (AtomChoice S)) (a : Fin T.length→Rat)
    (A : State (atomChoiceHypergraph T)) :
    actualTest A (test T a W)=W.actual (paidChoices T A) := by
  have head (x : BulkSite v g j) : A.valueAt (vacancy T a x)=flag (paidChoices T A) x := by
    change A.valueAt (vacancyFactor x)=_
    rw [empty_resource_value,flag,paidChoices,List.any_map]
    rfl
  simp only [actualTest,test,List.map_map,Function.comp_def,actualProduct,head,actual,score]

theorem read_mean (T : List (AtomChoice S)) (a : Fin T.length→Rat) :
    referenceTest (test T a W)=W.mean T a := by
  have head (x : BulkSite v g j) :
      (vacancy T a x).ref=1-rowStock (initial (atomChoiceHypergraph T)) x a :=
    vacancy_reference _ x _
  simp only [referenceTest,test,List.map_map,Function.comp_def,referenceProduct,head,mean,score]

end BulkVacancy
end BHPT.AtomPrep
