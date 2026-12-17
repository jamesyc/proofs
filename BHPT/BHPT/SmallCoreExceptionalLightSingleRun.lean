module
public import BHPT.SmallCoreExceptionalLightSingle
public import BHPT.SmallCoreExceptionalLightFamilyEntries

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
open HeavyDatedJob.LightChoice.Payment
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
    {Q W : List (Fin (m+1+p))}

noncomputable def lightStock (I : List (Fin t)) (x : Fin (m+1+p)) : Nat :=
  mass I (fun i=>nameCellMass Z (J:=jobs i) x)

noncomputable def LightRun.missingInvoice :
    {I : List (Fin t)}→{S U : Z.LightWorld (t:=t)}→
    Z.LightRun jobs Q W I S U→Fin (m+1+p)→Nat
  | _,_,_,.done _,_ => 0
  | _,_,_,.step _ B R,x => mass (B.missedSources Z x) (tipCount _) + R.missingInvoice x

noncomputable def LightRun.singleMean {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (A : Z.LightRun jobs Q W I S U) (x : Fin (m+1+p)) : Rat :=
  rowMass (A.paidEntries Z jobs Q W) (fun e=>e.center
    (fun a=>((a.map (LightMark.single x)).getD 0:Rat)))

theorem LightRun.single_bounds {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (A : Z.LightRun jobs Q W I S U) (x : Fin (m+1+p))
    (lo hi : Nat) (lower : lo≤333*Q.length/1000)
    (upper : ∀ i∈I,∀ u,(jobs i).cell u⊆Q ∧ ((jobs i).cell u).Nodup ∧ ((jobs i).cell u).length≤hi) :
    A.singleMean Z jobs x*(lo:Rat)≤(Z.lightStock jobs I x:Rat) ∧
    (Z.lightStock jobs I x:Rat)≤A.singleMean Z jobs x*(hi:Rat)+(A.missingInvoice Z jobs x:Rat) := by
  induction A with
  | done =>
    change 0*(lo:Rat)≤(0:Rat) ∧ (0:Rat)≤0*(hi:Rat)+(0:Rat)
    simp only [Rat.zero_mul,Rat.add_zero,Rat.le_refl,and_self]
  | @step i I S U qBan wBan C B rest ih =>
    have tail := ih (fun j h=>upper j (List.mem_cons_of_mem _ h))
    have main := B.entered_single_bounds Z x lo hi
      (fun e em=>Nat.le_trans lower (B.entered_cell Z e em).2)
      (fun e em=>Nat.le_trans (e.nd.length_le_of_subset (B.entered_cell Z e em).1)
        (upper i List.mem_cons_self _).2.2)
    have eq : (LightRun.step C B rest).singleMean Z jobs x =
      B.enteredMean Z x+rest.singleMean Z jobs x := by
      simp only [LightRun.singleMean,LightRun.paidEntries,enteredMean,rowMass,List.map_append,List.sum_append,List.map_map] <;> rfl
    rw [eq]
    change _≤((nameCellMass Z (J:=jobs i) x+Z.lightStock jobs I x:Nat):Rat) ∧
      ((nameCellMass Z (J:=jobs i) x+Z.lightStock jobs I x:Nat):Rat)≤
        _+((mass (B.missedSources Z x) (tipCount (fam i))+rest.missingInvoice Z jobs x:Nat):Rat)
    simp only [Rat.add_mul,Rat.natCast_add]
    exact ⟨by grind,by grind⟩

end BHPT.SmallCore.Regular.Layout
