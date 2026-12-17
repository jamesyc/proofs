module
public import BHPT.PathChestCutSpecial

@[expose] public section

/-! Task incidence is measured over original rows. Its mean is
forced by the exact number of outstanding pairs, not by an
extra assumption relating a mask parameter and the guest count. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

theorem duty_rows (A : List (Fin j × Fin b)) (nd : A.Nodup) (i : Fin b) :
    A.countP (fun x => x.2 == i) = FStock.guestCount (fun s => task A s i) := by
  let U := A.filter (fun x => x.2 == i)
  let V := (List.finRange j).filter fun s => task A s i
  have du : U.Nodup := nd.filter _
  have dv : (V.map fun s => (s,i)).Nodup :=
    nodup_key_of_injective_on _ _ ((List.nodup_finRange j).filter _) (fun _ _ e => congrArg Prod.fst e)
  have eq (x : Fin j × Fin b) : x∈U ↔ x∈V.map fun s => (s,i) := by
    constructor
    · intro h
      obtain ⟨p,r⟩ := List.mem_filter.mp h
      have e : x.2=i := beq_iff_eq.mp r
      exact List.mem_map.mpr ⟨x.1,List.mem_filter.mpr ⟨List.mem_finRange _,
        decide_eq_true (show (x.1,i)∈A by rwa [←e])⟩, Prod.ext rfl e.symm⟩
    · intro h
      obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp m).2,beq_self_eq_true _⟩
  have h := Nat.le_antisymm (du.length_le_of_subset (fun x hx => (eq x).mp hx))
    (dv.length_le_of_subset (fun x hx => (eq x).mpr hx))
  rw [List.length_map] at h
  simp only [FStock.guestCount,List.countP_eq_length_filter]
  exact h

theorem duties_total (A : List (Fin j × Fin b)) :
    ((List.finRange b).map fun i => (A.countP (fun x => x.2 == i) : Rat)).sum = (A.length:Rat) := by
  simp only [←sum_events]
  rw [rat_sum_map_swap]
  have single (x : Fin j × Fin b) :
      ((List.finRange b).map fun i => indicator (x.2==i)).sum = 1 := by
    rw [sum_events]
    have h : BEq.beq x.2 = (fun i => i == x.2) := funext fun i => by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact Eq.comm
    rw [h]
    change ((List.finRange b).count x.2:Rat)=1
    simp only [(List.nodup_finRange b).count,List.mem_finRange,ite_true,Rat.natCast_ofNat]
  simp only [single,rat_sum_const,Rat.mul_one]

theorem Census.duty_mean {δ : Role→Rat} {z : Rat}
    (h : Census L D.pending (afterWalls D P) δ z) (z0 : 0≤z) (hb : 0<b) :
    Near (δ .z*j) (((j:Rat)*q)*(b:Rat)⁻¹) z := by
  have p := dense_near (List.finRange b) (fun i => (D.pending.countP (fun x => x.2 == i) : Rat))
    (fun i _ => by rw [duty_rows _ D.pending_nodup]; exact h.duties i)
    (by rw [List.length_finRange]; exact Rat.le_refl) z0
  rw [duties_total,D.pending_length,Rat.natCast_mul,List.length_finRange] at p
  have b0 := Rat.natCast_pos.mpr hb
  have eq := Rat.inv_mul_cancel (b:Rat) (Rat.ne_of_gt b0)
  obtain ⟨x,y⟩ := p.symm
  constructor <;> apply Rat.le_of_mul_le_mul_right _ b0
  · rw [Rat.add_mul,Rat.mul_assoc _ (b:Rat)⁻¹,eq,Rat.mul_one,Rat.mul_comm z]
    exact x
  · rw [Rat.mul_assoc _ (b:Rat)⁻¹,eq,Rat.mul_one,Rat.add_mul,Rat.mul_comm z]
    exact y

theorem Census.short {δ : Role→Rat} {z : Rat}
    (h : Census L D.pending (afterWalls D P) δ z) (z0 : 0≤z) (hb : 0<b)
    (a : Bool) (i : Fin b) :
    Near (endIncidence (FStock.named L a i) (L.pendingPairs D.pending):Rat)
      (((j:Rat)*q)*(b:Rat)⁻¹) (z+z) := by
  have p := (h.duties i).combine (h.duty_mean z0 hb)
  rw [←duty_rows _ D.pending_nodup] at p
  cases a
  · rw [show FStock.named L false i=L.left.toFun i from rfl,L.left_duties]
    exact p
  · rw [show FStock.named L true i=L.right.toFun i from rfl,L.right_duties]
    exact p

end BHPT.PathCase.StageG
