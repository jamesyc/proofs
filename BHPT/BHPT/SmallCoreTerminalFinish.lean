module
public import BHPT.SmallCoreTerminalWholeLedger

@[expose] public section

/-! Final regular embeddings together with the exact host partition:
prior non-regular receipts are kept verbatim. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
variable (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom)

noncomputable def terminalInternalNames (i : Fin Z.l) : List (Orientation.Arc (m+1+p)) :=
  ((Edge.complete (width n R)).map Subtype.val).map (Z.suffixPanel A l3 used room i).liftName

noncomputable def panelNames (i : Fin Z.l) : List (Orientation.Arc (m+1+p)) :=
  (Z.suffixPanel A l3 used room i).bill.spent.map Subtype.val

private theorem flatMap_partition (L : List αt) (f a b c : αt→List βt)
    (each : ∀ i∈L,(f i).Perm (a i++b i++c i)) :
    (L.flatMap f).Perm (L.flatMap a++L.flatMap b++L.flatMap c) := by
  induction L with
  | nil => simp
  | cons i tail ih =>
    simp only [List.flatMap_cons]
    have z := (each i List.mem_cons_self).append (ih (fun j jm => each j (List.mem_cons_of_mem _ jm)))
    apply z.trans
    simp only [List.append_assoc]
    calc
      (a i ++ (b i ++ (c i ++ (List.flatMap a tail ++ (List.flatMap b tail ++ List.flatMap c tail))))).Perm
        (a i ++ (List.flatMap a tail ++ (b i ++ (c i ++ (List.flatMap b tail ++ List.flatMap c tail))))) := by
          apply List.Perm.append_left
          simpa only [List.append_assoc] using
            (((List.perm_append_comm (l₁:=b i++c i) (l₂:=List.flatMap a tail))).append_right
              (List.flatMap b tail++List.flatMap c tail))
      _ |>.Perm (a i ++ (List.flatMap a tail ++ (b i ++ (List.flatMap b tail ++ (c i ++ List.flatMap c tail))))) := by
        apply (List.Perm.append_left _)
        apply (List.Perm.append_left _)
        apply (List.Perm.append_left _)
        simpa only [List.append_assoc] using
          ((List.perm_append_comm (l₁:=c i) (l₂:=List.flatMap b tail)).append_right (List.flatMap c tail))

namespace TerminalCross
variable {Z A l3 used room} (Q : Z.TerminalCross A l3 used room)

include Q in
theorem all_regular_graft (oldNonregular : List (Orientation.Arc (m+1+p)))
    (oldSplit : (oldNonregular++(List.finRange Z.l).flatMap (Z.terminalInternalNames A l3 used room)).Perm used)
    (cycleClear : ∀ i u v,Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc (cycSucc i)).toFun v)∉used)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈used)
    (inside : ∀ i u v,u≠v→Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc i).toFun v)∈used)
    (oldND : used.Nodup)
    (oldReal : ∀ x∈used,∃ e : Edge (m+1+p),e.val=x) :
    let regular i := BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len
    ∃ E : (i : Fin Z.l)→(j : Fin (width n R))→Edge.Embedding ((regular i) j).order (m+1+p),
      (∀ i j x,x∈((Z.regRow i).paid.core.frames j).live→
        (E i j).toFun x=(Z.regLoc i).toFun (((Z.regRow i).paid.core.frames j).placed.image x)) ∧
      (oldNonregular++(List.finRange Z.l).flatMap (fun i =>
        (Leaf.occurrences (regular i)).map (fun a => (Edge.map (E i a.1) a.2).val))).Perm
          ((Edge.complete (m+1+p)).map Subtype.val) := by
  classical
  dsimp only
  let E i := Classical.choose (Q.graft_original i)
  refine ⟨E,fun i => (Classical.choose_spec (Q.graft_original i)).1,?_⟩
  let T i := (List.finRange (Z.suffixPanel A l3 used room i).remainder.length).map (Q.named i)
  have total := flatMap_partition (List.finRange Z.l) _ (Z.terminalInternalNames A l3 used room)
    (Z.panelNames A l3 used room) T (fun i _ => (Classical.choose_spec (Q.graft_original i)).2)
  apply (total.append_left oldNonregular).trans
  have q := (oldSplit.append_right (Z.newPanelNames A l3 used room)).append Q.names_exact
  have rejoin := q.trans (Z.exact_host_partition A l3 used room cycleClear fringe inside oldND oldReal)
  unfold panelNames
  simpa only [List.append_assoc,newPanelNames,panelNames,TerminalCross.names,T] using rejoin

end TerminalCross
end BHPT.SmallCore.Regular.Layout
