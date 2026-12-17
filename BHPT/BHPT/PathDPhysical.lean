module
public import BHPT.PathDHorizontal

@[expose] public section

/-! Rejoin the two projections to get full original-host counts. The
special host is excluded exactly, not by an asymptotic density convention. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

private theorem pairs (L : SideLayout b) (f : V→Bool) (A : List (Fin b)) :
    (L.pairSlots A).countP f =
    A.countP (fun x => f (FStock.named L false x)) +
    A.countP (fun x => f (FStock.named L true x)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change ([L.left.toFun a,L.right.toFun a] ++ L.pairSlots A).countP f = _
    rw [List.countP_append,ih]
    simp only [List.countP_cons,List.countP_nil,FStock.named,FStock.embed,
      Bool.false_eq_true,↓reduceIte]
    omega

theorem split_active (L : SideLayout b) (f : V→Bool) (off : f L.special=false) :
    (List.finRange (hostOrder b)).countP f =
    (List.finRange b).countP (fun x => f (FStock.named L false x)) +
    (List.finRange b).countP (fun x => f (FStock.named L true x)) := by
  have nd : (L.special :: L.pairSlots (List.finRange b)).Nodup :=
    List.nodup_cons.mpr ⟨Projection.remainder_false_at_o L,
      L.selected_pairSlots_nodup (List.nodup_finRange b)⟩
  have p : (List.finRange (hostOrder b)).Perm (L.special :: L.pairSlots (List.finRange b)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr
    intro x
    refine ⟨fun _ => ?_,fun _ => List.mem_finRange _⟩
    rcases L.exhaustive x with h|⟨i,rfl⟩|⟨i,rfl⟩
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons_of_mem _
        ((Projection.pairSlot_site L false i).mpr (List.mem_finRange _))
    · exact List.mem_cons_of_mem _
        ((Projection.pairSlot_site L true i).mpr (List.mem_finRange _))
  rw [p.countP_eq f,List.countP_cons,pairs,off]
  simp

noncomputable def poolLine (i : Fin j) (s : Bool) (A : List V) : DPair.Probe b j :=
  ⟨fun a => (A.all fun x => AdjBit G (FStock.named L s a) x) &&
    D.before i (FStock.named L s a),[(i,false)]⟩

noncomputable def pickedLine (L : SideLayout b) (G : Graph (hostOrder b))
    (i : Fin j) (s : Bool) (x : V) : DPair.Probe b j :=
  ⟨fun a => AdjBit G x (FStock.named L s a),[(i,true)]⟩

theorem pool_count (i : Fin j) (A : List V) :
    (common G (pool D i) A).length =
      (poolLine D i false A).count (DPair.across j b) (table D) +
      (poolLine D i true A).count (DPair.across j b) (table D) := by
  rw [common,pool,←List.countP_eq_length_filter,List.countP_filter,split_active L]
  · have eq (s : Bool) :
        (poolLine D i s A).read (DPair.across j b) (table D) =
        fun x => (A.all fun y => AdjBit G (FStock.named L s x) y) &&
          D.free i (FStock.named L s x) := by
      funext x
      simp [DPair.Probe.read,poolLine,DPair.across,free_at,Bool.and_assoc]
    rw [DPair.Probe.count,DPair.Probe.count,eq,eq]
  · simp [DBook.free]

theorem picked_count (i : Fin j) (x : V) :
    ((D.pick i).all.filter (AdjBit G x)).length =
      (pickedLine L G i false x).count (DPair.across j b) (table D) +
      (pickedLine L G i true x).count (DPair.across j b) (table D) := by
  let f := fun z => AdjBit G x z
  let p := fun z => decide (z∈(D.pick i).all)
  have eq : (D.pick i).all.Perm ((List.finRange (hostOrder b)).filter p) := by
    apply (List.perm_ext_iff_of_nodup (D.pick i).nd ((List.nodup_finRange _).filter _)).mpr
    intro y
    simp [p]
  change ((D.pick i).all.filter f).length = _
  rw [←List.countP_eq_length_filter,eq.countP_eq f,List.countP_filter,split_active L]
  · have bit (s : Bool) (z) : p (FStock.named L s z) = table D (i,z) :=
      Bool.eq_iff_iff.mpr (by rw [selected_iff D i s]; simp [p])
    have read (s : Bool) :
        (pickedLine L G i s x).read (DPair.across j b) (table D) =
        fun z => f (FStock.named L s z) && p (FStock.named L s z) := by
      funext z
      simp [DPair.Probe.read,pickedLine,DPair.across,f,bit]
    rw [DPair.Probe.count,DPair.Probe.count,read,read]
  · have off : L.special∉(D.pick i).all := by
      rw [(D.pick i).names]
      exact Projection.remainder_false_at_o L
    simp [p,off]

noncomputable def oldNeighbors (i : Fin j) (x : V) : Rat :=
  (((D.oldAnchors i).filter (AdjBit G x)).length:Rat)

theorem split_neighbors (i : Fin j) (x : V) :
    neighbors D i x = oldNeighbors D i x +
      (((pickedLine L G i false x).count (DPair.across j b) (table D):Rat) +
       ((pickedLine L G i true x).count (DPair.across j b) (table D):Rat)) := by
  rw [←Rat.natCast_add,←picked_count]
  exact D.anchor_adjacent_count i x

end BHPT.PathCase.StageG.Arm
