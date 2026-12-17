module
public import BHPT.PathChestDMeasured

@[expose] public section

/-! Reindex the literal D arms by original row and request. The false
arm runs old-to-new and the true arm new-to-old; each original
endpoint has one occurrence in the exact anchor bill. -/
namespace BHPT.PathCase
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.SmallCore StageG

namespace DBook
variable {b j q m : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

private theorem sum_flat {α : Type} (S : List α) (f : α→List Rat) :
    (S.flatMap f).sum=(S.map fun x => (f x).sum).sum := by
  induction S with
  | nil => rfl
  | cons x S ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem arm_rows (D : DBook I L G j q) (f : Fin j → V → V → Rat) :
    ((List.finRange (keys j q).length).map fun a =>
      let k := (keys j q).get a
      f k.1.1 (D.arm k).start (D.arm k).stop).sum =
    ((List.finRange j).map fun i =>
      ((List.finRange q).map fun a => f i (D.old i a false) (D.new i a false)+
        f i (D.new i a true) (D.old i a true)).sum).sum := by
  let val (k : Key j q) := f k.1.1 (D.arm k).start (D.arm k).stop
  change ((List.finRange (keys j q).length).map (val ∘ (keys j q).get)).sum = _
  rw [←List.map_map,get_list,keys,List.map_flatMap,sum_flat]
  have e (z : Fin j×Fin q) :
      ([(z,false),(z,true)].map val).sum =
      f z.1 (D.old z.1 z.2 false) (D.new z.1 z.2 false)+
      f z.1 (D.new z.1 z.2 true) (D.old z.1 z.2 true) := by
    simp [val,arm,Rat.add_zero]
  rw [List.map_congr_left (fun z _ => e z)]
  rw [DPair.addresses,List.map_flatMap,sum_flat]
  simp only [List.map_map,Function.comp_def]

theorem paid_arm_rows (D : DBook I L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (f : Fin j → V → V → Rat) :
    (P.choices.map fun a =>
      let k := (keys j q).get a.1
      f k.1.1 (D.arm k).start (D.arm k).stop).sum =
    ((List.finRange j).map fun i =>
      ((List.finRange q).map fun a => f i (D.old i a false) (D.new i a false)+
        f i (D.new i a true) (D.old i a true)).sum).sum := by
  rw [←D.arm_rows]
  let val (i : Fin (keys j q).length) := f ((keys j q).get i).1.1
    (D.arm ((keys j q).get i)).start (D.arm ((keys j q).get i)).stop
  have h := rat_sum_perm P.allJobs val
  simpa only [List.map_map,Function.comp_def,val] using h

theorem arms_each_anchor (D : DBook I L G j q) (f : Fin j → V → Rat) :
    ((List.finRange (keys j q).length).map fun a =>
      let k := (keys j q).get a
      f k.1.1 (D.arm k).start+f k.1.1 (D.arm k).stop).sum =
    ((List.finRange j).map fun i =>
      ((List.finRange q).map fun a =>
        (f i (D.old i a false)+f i (D.old i a true))+
        (f i (D.new i a false)+f i (D.new i a true))).sum).sum := by
  rw [D.arm_rows (fun i x y => f i x+f i y)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  ac_rfl

theorem arms_each_row (D : DBook I L G j q) (cost : Fin j→Rat) :
    ((List.finRange (keys j q).length).map fun a =>
      cost ((keys j q).get a).1.1).sum =
    ((List.finRange j).map fun i => ((2*q:Nat):Rat)*cost i).sum := by
  rw [D.arm_rows (fun i _ _ => cost i)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [rat_sum_const,List.length_finRange,Rat.natCast_mul,Rat.natCast_ofNat]
  grind only

/-- A guest slot fibre sees just its own named row even though all
realized D arms are carried by one global physical payment. -/
theorem paid_arms_for_guest (D : DBook I L G j q)
    (P : PaidOrdinaryAtoms D.roster.templates) (i : Fin j) (f : V → V → Rat) :
    (P.choices.map fun a =>
      let k := (keys j q).get a.1
      if (D.arm k).guest = D.guest i then f (D.arm k).start (D.arm k).stop else 0).sum =
    ((List.finRange q).map fun a => f (D.old i a false) (D.new i a false)+
      f (D.new i a true) (D.old i a true)).sum := by
  let z (k : Fin j) := ((List.finRange q).map fun a =>
    f (D.old k a false) (D.new k a false)+f (D.new k a true) (D.old k a true)).sum
  have e : ∀ k : Fin j,D.guest k = D.guest i ↔ k=i :=
    fun _ => ⟨D.guestInj,congrArg D.guest⟩
  change (P.choices.map fun a =>
    let k := (keys j q).get a.1
    if D.guest k.1.1 = D.guest i then f (D.arm k).start (D.arm k).stop else 0).sum=z i
  rw [D.paid_arm_rows P (fun k x y => if D.guest k=D.guest i then f x y else 0)]
  have each (k : Fin j) :
      ((List.finRange q).map fun a =>
        (if D.guest k=D.guest i then f (D.old k a false) (D.new k a false) else 0)+
        (if D.guest k=D.guest i then f (D.new k a true) (D.old k a true) else 0)).sum =
      if k == i then z i else 0 := by
    by_cases h : k=i
    · subst k
      simp [z]
    · have hne : D.guest k ≠ D.guest i := fun q => h ((e k).mp q)
      simp [hne,beq_eq_false_iff_ne.mpr h,Rat.zero_add,rat_sum_const,Rat.mul_zero]
  rw [List.map_congr_left (fun k _ => each k),←sum_filter_as_ite,List.filter_beq,
    (List.nodup_finRange _).count_of_mem (List.mem_finRange i)]
  simp [Rat.add_zero]

end DBook
end BHPT.PathCase
