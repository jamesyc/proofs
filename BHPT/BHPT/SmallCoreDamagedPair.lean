module
public import BHPT.SmallCorePrescribedSizes
public import BHPT.SmallCoreAnchorMass

@[expose] public section

/-! One genuinely damaged interblock pair, Mixed §7: assign exact first
leaves to physical available edges, leaving the advertised number of
remaining neighbors at every head of the second block. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b p : Nat} {G : BipartiteCopies b b p} (L : Fin b→Fin b→Prop)

noncomputable def palette (y : Fin b) : List (Fin b) := by
  classical exact (List.finRange b).filter (fun x => decide (L x y))

theorem palette_mem {y x : Fin b} : x∈palette L y ↔ L x y := by
  classical simp [palette]

theorem palette_size (y : Fin b) :
    (palette L y).length+(forbiddenSide L y).length=b := by
  classical
  have h := Graph.length_filter_split (List.finRange b) (fun x => decide (L x y))
  rwa [List.length_finRange] at h

noncomputable def firstTarget (s : Nat) (y : Fin b) : Nat := (palette L y).length-s

private theorem target_total (s : Nat) (room : ∀ y,s≤(palette L y).length)
    (size : p+b*s=mass (List.finRange b) (fun y => (palette L y).length)) :
    mass (List.finRange b) (firstTarget L s)=p := by
  let A := List.finRange b
  have eq : (fun y => firstTarget L s y+s)=(fun y => (palette L y).length) :=
    funext (fun y => Nat.sub_add_cancel (room y))
  rw [←eq,mass_add,mass_const,List.length_finRange,Nat.mul_comm s] at size
  omega

private theorem target_prices (s F : Nat) (k : Rat) (b0 : 0<b)
    (size : p+b*s=mass (List.finRange b) (fun y => (palette L y).length))
    (ratio : (p:Rat)=(b:Rat)*k) (headCap : ∀ y,(forbiddenSide L y).length≤F)
    (room : s+F≤b) :
    ∀ y,(k-(F:Rat)≤(firstTarget L s y:Rat) ∧ (firstTarget L s y:Rat)≤k+(F:Rat)) ∧
      s≤(palette L y).length := by
  have h := DegreeLedger.sum_map_le (List.finRange b) (fun y => (forbiddenSide L y).length)
    (fun _ => F) (fun y _ => headCap y)
  change mass (List.finRange b) (fun y => (forbiddenSide L y).length)≤mass (List.finRange b) (fun _ => F) at h
  rw [mass_const,List.length_finRange] at h
  let M := mass (List.finRange b) (fun y => (forbiddenSide L y).length)
  have mEq : p+b*s+M=b*b := by
    have fn := funext (palette_size L)
    have m := congrArg (mass (List.finRange b)) fn
    rw [mass_add,mass_const,List.length_finRange] at m
    change mass (List.finRange b) (fun y => (palette L y).length)+M=b*b at m
    omega
  have mR := congrArg (fun t : Nat => (t:Rat)) mEq
  push_cast at mR
  rw [ratio] at mR
  have nonneg : 0≤(M:Rat) := Rat.natCast_nonneg
  have p₁ : (b:Rat)*(k+(s:Rat))≤(b:Rat)*(b:Rat) := by grind
  have p₂ : (b:Rat)*(b:Rat)≤(b:Rat)*(k+(s:Rat)+(F:Rat)) := by
    have mCap := Rat.natCast_le_natCast.mpr h
    change (M:Rat)≤((F*b : Nat):Rat) at mCap
    rw [Rat.natCast_mul] at mCap
    grind
  have lo := Rat.le_of_mul_le_mul_left p₁ (Rat.natCast_pos.mpr b0)
  have hi := Rat.le_of_mul_le_mul_left p₂ (Rat.natCast_pos.mpr b0)
  intro y
  have rows := palette_size L y
  have cap := headCap y
  have sAvail : s≤(palette L y).length := by omega
  have buy := congrArg (fun t : Nat => (t:Rat)) (Nat.sub_add_cancel sAvail)
  change ((firstTarget L s y + s : Nat):Rat)=(palette L y).length at buy
  rw [Rat.natCast_add] at buy
  have rowsR := congrArg (fun t : Nat => (t:Rat)) rows
  rw [Rat.natCast_add] at rowsR
  have capR := Rat.natCast_le_natCast.mpr cap
  exact ⟨⟨by grind,by grind⟩,sAvail⟩

noncomputable def secondHeads (C : Paint G L) (y : Fin b) : List (Fin b) := by
  classical
  exact (palette L y).filter fun x => decide (¬∃ e,G.left e=x ∧ C.color e=y)

theorem second_heads_mem (C : Paint G L) {x y : Fin b} :
    x∈secondHeads L C y ↔ L x y ∧ ¬∃ e,G.left e=x ∧ C.color e=y := by
  classical simp [secondHeads,palette_mem]

theorem second_heads_nd (C : Paint G L) (y : Fin b) : (secondHeads L C y).Nodup :=
  ((List.nodup_finRange _).filter _).filter _

theorem second_heads_size (s : Nat) (C : Paint G L)
    (counts : ∀ y,C.count y=firstTarget L s y)
    (room : ∀ y,s≤(palette L y).length) (y : Fin b) : (secondHeads L C y).length=s := by
  classical
  let P := ((C.fiber y).map G.left)
  let used := (palette L y).filter (fun x => decide (∃ e,G.left e=x ∧ C.color e=y))
  have once : P.Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange p).filter _).imp_of_mem
    intro u v uF vF ne eq
    exact ne (C.leftOnce u v eq ((C.fiber_mem.mp uF).trans (C.fiber_mem.mp vF).symm))
  have perm : P.Perm used := (List.perm_ext_iff_of_nodup once ((List.nodup_finRange _).filter _ |>.filter _)).mpr (by
    intro x
    constructor
    · intro xm
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp xm
      have eq := C.fiber_mem.mp em
      exact List.mem_filter.mpr ⟨(palette_mem L).mpr (eq ▸ C.legal e),decide_eq_true ⟨e,rfl,eq⟩⟩
    · intro m
      obtain ⟨e,eq,col⟩ : ∃ e,G.left e=x ∧ C.color e=y :=
        of_decide_eq_true (List.mem_filter.mp m).2
      exact List.mem_map.mpr ⟨e,C.fiber_mem.mpr col,eq⟩)
  have both := Graph.length_filter_split (palette L y) (fun x => decide (∃ e,G.left e=x ∧ C.color e=y))
  change used.length+(secondHeads L C y).length=(palette L y).length at both
  rw [←perm.length_eq,List.length_map] at both
  change C.count y+_=_ at both
  rw [counts y] at both
  unfold firstTarget at both
  have r := room y
  omega

/-- The naturally prescribed first target is each actual head's
available cross degree less its required second share. After payment,
every head has *exactly* that second share available. -/
theorem damaged_first {s D F : Nat} (k : Rat) (k0 : 0<k) (b0 : 0<b)
    (ratio : (p:Rat)=(b:Rat)*k) (thin : k≤(49:Rat)/100*(b:Rat))
    (size : p+b*s=mass (List.finRange b) (fun y => (palette L y).length))
    (room : s+F≤b)
    (degLeft : ∀ x,G.leftDegree x≤D) (degRight : ∀ y,G.rightDegree y≤D)
    (deg : (D:Rat)≤(1+eps)*k) (sparse : (F:Rat)≤eps*k)
    (tailCap : ∀ x,(forbiddenColors L x).length≤F)
    (headCap : ∀ y,(forbiddenSide L y).length≤F) :
    ∃ C : Paint G L,(∀ y,C.count y=firstTarget L s y) ∧
      ∀ y,(secondHeads L C y).length=s := by
  have info y := target_prices L s F k b0 size ratio headCap room y
  have tot := target_total L s (fun y => (info y).2) size
  have lo y : (1-eps)*k≤(firstTarget L s y:Rat) := by
    have a := (info y).1.1
    grind
  have hi y : (firstTarget L s y:Rat)≤(1+eps)*k := by
    have a := (info y).1.2
    grind
  obtain ⟨C,counts⟩ := exact_sizes k D F k0 b0 ratio thin tot degLeft degRight deg sparse
    tailCap headCap lo hi
  exact ⟨C,counts,second_heads_size L s C counts (fun y => (info y).2)⟩

end BHPT.SmallCore.BipartiteCopies.Prescribed
