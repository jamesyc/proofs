module
public import BHPT.SmallCoreSpreadAll
public import BHPT.SmallCoreExceptionalSpreadNativeTape

@[expose] public section
namespace BHPT.SmallCore.ExceptionalSpread
open Assisted DiffuseOwner
variable {m w : Nat} {F : Family m} {H : Graph w}
variable {live : (i : Fin m)→List (Fin (F i).order)}
variable (sites : (i : Fin m)→List (Fin (F i).order))
variable (label : Fin m→Fin w)

open Regular.Layout.SpreadMarch

theorem get_all (L : List α) : (List.finRange L.length).map L.get=L := by
  apply List.ext_getElem <;> simp

theorem sum_get (L : List α) (f : α→Nat) :
    mass (List.finRange L.length) (fun i => f (L.get i))=mass L f := by
  change ((List.finRange L.length).map (f ∘ L.get)).sum=_
  rw [←List.map_map,get_all];rfl

theorem no_loss (T : Tree) (L : List (Fin T.order)) (inc : L⊆T.coreLabels) (u) :
    freeTips T L u=withheldLeaves T.graph u := by
  unfold freeTips
  apply List.filter_eq_self.mpr
  intro v hm
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  intro vl
  have a : 2≤T.graph.degree v := of_decide_eq_true (List.mem_filter.mp (inc vl)).2
  have := (withheld_degree _ _ _ hm).1
  omega

theorem filter_card (l : List α) (P : α→Bool) :
    (l.filter P).length=mass l (fun x => if P x then 1 else 0) := by
  have a := DegreeLedger.sum_filter_as_weight l P (fun _ => 1)
  change mass (l.filter P) (fun _ => 1)=_ at a
  rw [mass_const,Nat.one_mul] at a
  exact a

variable (pos : (i : Fin m)→Fin (F i).order→Fin m)
abbrev copyGraph := nativeAuxGraph (live:=live) sites (fun i u => pos i u.val)

theorem copy_filter (core : ∀ i,live i⊆(F i).coreLabels)
    (P : Fin m→Fin m→Bool) :
    ((List.finRange (auxTape (live:=live) sites).length).filter (fun e =>
      P ((copyGraph (live:=live) sites pos).left e) ((copyGraph (live:=live) sites pos).right e))).length=
      mass (List.finRange m) (fun i => mass (sites i)
        (fun u => if P i (pos i u) then tipCount (F i) u else 0)) := by
  let L := auxTape (live:=live) sites
  let test := fun a : OriginalAux F => if P a.1 (pos a.1 a.2.1) then 1 else 0
  rw [filter_card]
  change mass (List.finRange L.length) (fun i => test (L.get i))=_
  rw [sum_get]
  unfold L auxTape
  rw [mass_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change mass ((auxRows (live:=live) sites i).map (Sigma.mk i)) test=_
  have eq : mass ((auxRows (live:=live) sites i).map (Sigma.mk i)) test=
      mass (auxRows (live:=live) sites i) (fun x => test ⟨i,x⟩) := by rw [mass,List.map_map];rfl
  rw [eq,auxRows,ticketRoster,mass_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [siteTickets,no_loss _ _ (core i),List.take_length]
  unfold mass
  rw [List.map_map]
  change mass (withheldLeaves (F i).graph u) (fun _ => if P i (pos i u) then 1 else 0)=_
  rw [mass_const]
  split <;> simp [tipCount]

theorem one_hot (a : Fin m) (f : Fin m→Nat) :
    mass (List.finRange m) (fun i => if i=a then f i else 0)=f a := by
  have p : ((List.finRange m).filter (fun i => decide (i=a))).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro i;simp
  have e := (p.map f).sum_nat
  rw [DegreeLedger.sum_filter_as_weight] at e
  simpa only [mass,decide_eq_true_eq,List.map_singleton,List.sum_singleton] using e

theorem copy_left (core : ∀ i,live i⊆(F i).coreLabels) (a : Fin m) :
    (copyGraph (live:=live) sites pos).leftDegree a=mass (sites a) (tipCount (F a)) := by
  apply Eq.trans (copy_filter sites pos core (fun i _ => decide (i=a)))
  apply Eq.trans _ (one_hot a (fun i => mass (sites i) (tipCount (F i))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i=a
  · simp [h]
  simp only [decide_eq_true_eq,h,ite_false]
  rw [mass_const,Nat.zero_mul]

theorem copy_right (core : ∀ i,live i⊆(F i).coreLabels) (j : Fin m) :
    (copyGraph (live:=live) sites pos).rightDegree j=
      mass (List.finRange m) (fun i => mass (sites i)
        (fun u => if pos i u=j then tipCount (F i) u else 0)) := by
  simpa only [decide_eq_true_eq,BipartiteCopies.crossing,BipartiteCopies.rightDegree,bucket] using copy_filter sites pos core (fun _ k => decide (k=j))

theorem copy_cross (core : ∀ i,live i⊆(F i).coreLabels) (I Y : List (Fin m)) :
    ((copyGraph (live:=live) sites pos).crossing I Y).length=
      mass (List.finRange m) (fun i => mass (sites i)
        (fun u => if i∈I ∧ pos i u∉Y then tipCount (F i) u else 0)) := by
  simpa only [decide_eq_true_eq,BipartiteCopies.crossing,BipartiteCopies.rightDegree,bucket] using copy_filter sites pos core (fun i k => decide (i∈I ∧ k∉Y))

end BHPT.SmallCore.ExceptionalSpread
