module
public import BHPT.PathCOddMenu

@[expose] public section

/-! Fresh J₀ reserves have no demanded fixed edge and never ask for an
adjacency to the ignored odd host. Their endpoint invoice is exact. -/
namespace BHPT.PathCase.CPrecharge.OddMenuRecipe
open BHPT.SmallCore
variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {a : CropAddress C}
  {raw : Fin m → Fin (hostOrder b) → Bool}

def ordinary (ends : leftEnd A a≠rightEnd A a) : OddMenuRecipe A a raw where
  inner := []
  pos := by simp
  posNodup := by simp
  siteNodup := by simp [ends]
  available := by simp

theorem ordinary_positions (ends : leftEnd A a≠rightEnd A a)
    (long : 0<originalLength a) :
    ((ordinary (raw:=raw) ends).menu long).fixed=[0,Fin.last (originalLength a)] := rfl

theorem ordinary_no_consecutive (ends : leftEnd A a≠rightEnd A a)
    (long : 2≤originalLength a)
    (i : Fin (originalLength a))
    (l : i.castSucc∈((ordinary (raw:=raw) ends).menu (by omega)).fixed)
    (r : i.succ∈((ordinary (raw:=raw) ends).menu (by omega)).fixed) : False := by
  simp only [ordinary_positions,List.mem_cons,List.not_mem_nil,or_false] at l r
  rcases l with l|l <;> rcases r with r|r <;>
    have e := congrArg Fin.val l <;> have f := congrArg Fin.val r <;>
    simp only [Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ] at e f <;> omega

def ordinaryNamed (ends : leftEnd A a≠rightEnd A a)
    (long : 2≤originalLength a)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false) :
    Named A :=
  (ordinary ends).toNamed (by omega) closed
    (fun i l r => False.elim (ordinary_no_consecutive ends long i l r))

theorem ordinary_emptyHeld (ends : leftEnd A a≠rightEnd A a)
    (long : 2≤originalLength a)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false) :
    (ordinaryNamed ends long closed).menu.heldEdges=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨i,_,_⟩ := List.mem_map.mp he
  have h := ((ordinaryNamed ends long closed).menu.fixedEdges_mem i.val).mp i.property
  exact ordinary_no_consecutive ends long i.val h.1 h.2

theorem ordinary_fixed_sites (ends : leftEnd A a≠rightEnd A a)
    (long : 2≤originalLength a)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false) (serial : Nat) :
    ((ordinaryNamed ends long closed).work A serial).fixedSites =
      [leftEnd A a,rightEnd A a] := by
  let R := ordinary (raw:=raw) ends
  have h0 : 0<originalLength a := by omega
  change (R.menu h0).fixed.map (R.menu h0).names=_
  rw [ordinary_positions]
  simp only [List.map_cons,List.map_nil,(R.fixed_left h0).2,(R.fixed_right h0).2]

theorem ordinary_clear_named (ends : leftEnd A a≠rightEnd A a)
    (long : 2≤originalLength a)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (serial : Nat) (o : Fin (hostOrder b)) (leftAway : leftEnd A a≠o)
    (rightAway : rightEnd A a≠o) :
    ∀ i j,j∈((ordinaryNamed ends long closed).work A serial).anchors.fixed →
    ((ordinaryNamed ends long closed).work A serial).anchors.names j=i → i≠o := by
  intro x j hj e
  have h := List.mem_map.mpr ⟨j,hj,e⟩
  change x∈((ordinaryNamed ends long closed).work A serial).fixedSites at h
  rw [ordinary_fixed_sites] at h
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using
    (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ leftAway) (fun h => (List.mem_singleton.mp h).symm ▸ rightAway)

end BHPT.PathCase.CPrecharge.OddMenuRecipe
