module
public import BHPT.AtomBulkFinishVacancy

@[expose] public section

/-! # Transfer of a vacancy polynomial across the sparse reserve repair

Terms can couple both kinds of resources and several prescribed
stars. Only tokens changed by the actual repair can affect their
truth value. We count those changes by the existing deficit ledger,
not by any assumed independence of the repair from the matching. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary

variable {v g j K M d : Nat} {S : Fin j → AtomTemplate v g}
    {T U : List (AtomChoice S)} {A : State (atomChoiceHypergraph T)}

def BulkStar.patch (P : List (AtomChoice S)) : BulkStar v g → List (BulkSite v g j)
  | .row i => ((P.flatMap AtomChoice.slots).filter (fun z => decide (z.1=i))).map (slotSite j)
  | .column y => ((P.flatMap AtomChoice.slots).filter (fun z => decide (z.2=y))).map (slotSite j)
  | .physical y => ((backupEdges P).filter (fun e => backupTouches e y)).map (physicalToken j)

theorem BulkStar.admits_patch (P : List (AtomChoice S)) (s : BulkStar v g) (x : BulkSite v g j)
    (h : s.admits x) (t : AtomChoice S) (m : t∈P) (hit : x∈t.2.footprint t.1) :
    x∈s.patch P := by
  have slot (i : Fin g) (y : Fin v) (q : freeSlotToken j i y∈t.2.footprint t.1) :
      (i,y)∈P.flatMap AtomChoice.slots :=
    List.mem_flatMap.mpr ⟨t,m,tupleMark_slot (mark := fun _ _ => true) (by
      obtain ⟨u,v⟩ := (t.2.exact_guest_slot t.1 i y).mp q
      obtain ⟨z,_,hz⟩ := List.mem_map.mp v
      exact ⟨u,z,rfl,hz⟩)⟩
  cases s with
  | row i =>
    obtain ⟨y,rfl⟩ := h
    exact List.mem_map.mpr ⟨(i,y),List.mem_filter.mpr ⟨slot i y hit,by simp⟩,rfl⟩
  | column y =>
    obtain ⟨i,rfl⟩ := h
    exact List.mem_map.mpr ⟨(i,y),List.mem_filter.mpr ⟨slot i y hit,by simp⟩,rfl⟩
  | physical y =>
    obtain ⟨e,u,rfl⟩ := h
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨t,m,(t.2.exact_physical t.1 e).mp hit⟩,u⟩,rfl⟩

namespace BulkStar

private theorem slot_guest_length (P : List (AtomChoice S)) (i : Fin g) :
    ((P.flatMap AtomChoice.slots).filter (fun z => decide (z.1=i))).length =
    (backupGuestTips P i).length := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    unfold backupGuestTips at ih ⊢
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.filter_cons]
    simp only [AtomChoice.slots,List.filter_map,Function.comp_def,List.length_map]
    by_cases h : (S t.1).guest=i <;> simp [h]

private theorem slot_host_length (P : List (AtomChoice S)) (y : Fin v) :
    ((P.flatMap AtomChoice.slots).filter (fun z => decide (z.2=y))).length =
    load (backupPlaced P) id y := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    unfold load backupPlaced at ih ⊢
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih]
    simp only [AtomChoice.slots,List.filter_map,Function.comp_def,List.length_map,
      List.flatMap_cons,id_eq,count,List.filter_append,List.length_append]


theorem patch_length (s : BulkStar v g) (R : BulkReceipt T U A M) {D μ : Rat}
    (plan : BulkReserve T U K D μ) (rank : ∀ a,(S a).free≤K) :
    (s.patch R.repair.paid).length≤(K+3)*M := by
  cases s with
  | row i =>
    rw [patch,List.length_map,slot_guest_length,Nat.mul_comm]
    exact Nat.le_trans (backup_guest_tip_limit R.repair.paid i K rank)
      (Nat.mul_le_mul (R.repairedDeficit (.inl i)) (by omega))
  | column y =>
    rw [patch,List.length_map,slot_host_length]
    exact Nat.le_trans (R.repair.hostCap y) (Nat.le_mul_of_pos_left _ (by omega))
  | physical y =>
    rw [patch,List.length_map]
    exact R.repairedEdgeDegree plan y

end BulkStar

namespace BulkVacancy
variable (W : BulkVacancy S) (h : W.Bound d)

def patch (P : List (AtomChoice S)) := W.cover.flatMap (BulkStar.patch P)

theorem bit_product (P : List (AtomChoice S)) (t : List (BulkSite v g j)) :
    (t.map (flag P)).prod=0 ∨ (t.map (flag P)).prod=1 := by
  induction t with
  | nil => exact .inr rfl
  | cons x t ih =>
    rw [List.map_cons,List.prod_cons,flag]
    cases P.any (fun a => decide (x∈a.2.footprint a.1)) with
    | true => exact .inl (Rat.zero_mul _)
    | false =>
      change 1*(t.map (flag P)).prod=0 ∨ 1*(t.map (flag P)).prod=1
      rwa [Rat.one_mul]

def affected (X : List (BulkSite v g j)) (t : List (BulkSite v g j)) : Bool :=
  X.any fun x => decide (x∈t)

include h in
theorem affected_count (X : List (BulkSite v g j)) :
    count W.terms (affected X) ≤ X.length*d := by
  induction X with
  | nil => simp [count,affected]
  | cons x X ih =>
    have u := h.occurrences x
    have r := count_or_le W.terms (fun t => decide (x∈t)) (affected X)
    change count W.terms (fun t => decide (x∈t) || affected X t)≤(X.length+1)*d
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem same (P V : List (AtomChoice S)) (t : List (BulkSite v g j))
    (covered : ∀ x∈t,∃ s∈W.cover,s.admits x)
    (none : affected (W.patch V) t=false) :
    (t.map (flag (P++V))).prod=(t.map (flag P)).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  have free : V.any (fun a => decide (x∈a.2.footprint a.1))=false := by
    apply Bool.eq_false_iff.mpr
    intro has
    obtain ⟨a,m,u⟩ := List.any_eq_true.mp has
    obtain ⟨s,hs,cs⟩ := covered x hx
    have mem : x∈W.patch V := List.mem_flatMap.mpr
      ⟨s,hs,s.admits_patch V x cs a m (of_decide_eq_true u)⟩
    have bad : affected (W.patch V) t=true := List.any_eq_true.mpr ⟨x,mem,decide_eq_true hx⟩
    rw [none] at bad
    contradiction
  rw [flag,flag,List.any_append,free,Bool.or_false]

include h in
theorem perturb (P V : List (AtomChoice S)) :
    Box (W.actual (P++V) - W.actual P) (((W.patch V).length*d:Nat):Rat) := by
  let X := W.patch V
  let f (t : List (BulkSite v g j)) := (t.map (flag (P++V))).prod - (t.map (flag P)).prod
  have b := sum_box (W.terms.filter (affected X)) f (fun _ => 1)
    (fun t _ => by
      have q := bit_product P t
      have r := bit_product (P++V) t
      unfold f
      constructor <;> grind)
  rw [rat_sum_const,Rat.mul_one,sum_filter_as_ite] at b
  have eq : (W.terms.map (fun t => if affected X t then f t else 0))=W.terms.map f := by
    apply List.map_congr_left
    intro t mt
    cases a : affected X t with
    | true => rfl
    | false =>
      change 0=f t
      unfold f
      rw [W.same P V t (h.covered t mt) a]
      grind
  rw [eq] at b
  unfold actual score
  rw [←rat_sum_map_sub]
  exact b.weaken (Rat.natCast_le_natCast.mpr (W.affected_count h X))

include h in
theorem after_repair (R : BulkReceipt T U A M) {D μ : Rat}
    (plan : BulkReserve T U K D μ) (rank : ∀ a,(S a).free≤K)
    (a : Fin T.length→Rat) (target : Rat)
    (hit : Box (W.actual (paidChoices T A)-W.mean T a) target) :
    Box (W.actual R.paid.choices-W.mean T a) (target+(((K+3)*M:Nat):Rat)*((d*d:Nat):Rat)) := by
  let V := R.repair.paid
  have width : (W.patch V).length ≤ d*((K+3)*M) :=
    Nat.le_trans (flatMap_length_bound W.cover _ _ (fun s _ => s.patch_length R plan rank))
      (Nat.mul_le_mul_right _ h.stars)
  have nat : (W.patch V).length*d≤((K+3)*M)*(d*d) := by
    rw [←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm ((K+3)*M)]
    exact width
  have le := Rat.natCast_le_natCast.mpr nat
  rw [Rat.natCast_mul (a:=(K+3)*M) (b:=d*d)] at le
  have b := hit.add ((W.perturb h (paidChoices T A) V).weaken le)
  rw [show ∀ x y z : Rat,x-y+(z-x)=z-y by intros; grind] at b
  rw [R.exactChoices]
  exact b

end BulkVacancy
end BHPT.AtomPrep
