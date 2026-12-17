module
public import BHPT.PathChestOuterInvoice

@[expose] public section

/-! The selected-anchor/free count is not a new quasirandomness
hypothesis: it is the two-letter task/free observation on the pre-D
table. Only the old-anchor/free observation has to be added. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)


def oldRows (x y : V) :=
  ((List.finRange j).filter fun i => D.free i y && decide (D.oldMask i x)).length

def pickedRows (x y : V) :=
  ((List.finRange j).filter fun i => D.free i y && decide (D.newMask i x)).length

theorem pending_iff (i : Fin j) (s : Bool) (z : Fin b) :
    (i,z)∈D.pending ↔ D.newMask i (FStock.named L s z) := by
  rw [D.newMask_iff]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,_,eq⟩ := List.mem_map.mp h
    have e : u=i := congrArg Prod.fst eq
    have n : D.idx u v=z := congrArg Prod.snd eq
    subst i; subst z
    exact ⟨v,s,by cases s <;> rfl⟩
  · rintro ⟨a,t,eq⟩
    have n : z=D.idx i a := by
      cases s <;> cases t
      · exact L.left.injective eq
      · exact False.elim (L.separate _ _ eq)
      · exact False.elim (L.separate _ _ eq.symm)
      · exact L.right.injective eq
    exact List.mem_map.mpr ⟨(i,a),DPair.mem_addresses _,Prod.ext rfl n.symm⟩

private def color (s : Bool) : Role := if s then .y else .x

private theorem observe (a k : Fin b) (s t : Bool) (i : Fin j) :
    [(color t,k),(.z,a)].all (rowTerm L D.pending (freeWalls D) i) =
      (D.free i (FStock.named L t k) && decide (D.newMask i (FStock.named L s a))) := by
  have eq : task D.pending i a=decide (D.newMask i (FStock.named L s a)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [task,decide_eq_true_eq,pending_iff D i s]
  cases t <;> simp [rowTerm,color,vacant,freeWalls,eq]

theorem picked_rows (live : Live L G) {before : Role→Rat} {f r : Rat}
    (x0 : before .x=f) (y0 : before .y=f)
    (rows : actualRows L D.pending (freeWalls D) before r)
    {x y : V} (adj : G.Adj x y) :
    Near (pickedRows D x y:Rat) (f*before .z*(j:Rat)) r := by
  obtain ⟨e,he,dir⟩ := adj
  have active : x≠L.special ∧ y≠L.special := by
    obtain ⟨u,v⟩ := live.active _ he
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,v⟩
    · exact ⟨v,u⟩
  obtain ⟨s,a,rfl⟩ := named active.1
  obtain ⟨t,k,rfl⟩ := named active.2
  have apart : a≠k := by
    rcases dir with ⟨l,z⟩|⟨l,z⟩
    · exact distinct live he l z
    · exact (distinct live he z l).symm
  have side : before (color t)=f := by cases t;exact x0;exact y0
  have held := rows [(color t,k),(.z,a)] ⟨by change 2≤4; decide,by simp [apart.symm]⟩
  simpa only [FStock.guestCount,observe D a k s t,guestProduct,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,side,Rat.mul_one,List.countP_eq_length_filter,pickedRows] using held

end BHPT.PathCase.StageG.Arm
