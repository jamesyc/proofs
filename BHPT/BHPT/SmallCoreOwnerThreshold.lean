module
public import BHPT.SmallCoreOwnerLeafStock

@[expose] public section

/-! Find the actual weighted upper-tail threshold and a roster of
original guests, then start the protected block placement. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility SampleFactorial.Tickets
variable {b : Nat}

def above (T : Tree) (k : Nat) : List (Fin T.order) :=
  T.coreLabels.filter (fun u => decide (k≤tipCount T u))

theorem above_mem (T : Tree) (k : Nat) (u : Fin T.order) :
    u∈above T k ↔ u∈T.coreLabels ∧ k≤tipCount T u := by simp [above]

theorem above_nd (T : Tree) (k : Nat) : (above T k).Nodup :=
  ((List.nodup_finRange _).filter _).filter _

def aboveWeight (T : Tree) (k : Nat) : Rat :=
  rowMass (above T k) (fun u => (tipCount T u:Rat))

def aboveTotal (F : Family b) (k : Nat) : Rat :=
  rowMass (List.finRange b) (fun i => aboveWeight (F i) k)

theorem above_size (T : Tree) (k : Nat) (large : 2≤T.size) :
    aboveWeight T k≤(T.size:Rat) := by
  unfold aboveWeight above
  rw [rowMass_filter]
  have sub := rowMass_le T.coreLabels (fun x => if decide (k≤tipCount T x) then
    (tipCount T x:Rat) else 0) (fun x => (tipCount T x:Rat)) (fun x _ => by
    split <;> first | exact Rat.le_refl | exact Rat.natCast_nonneg)
  apply Rat.le_trans sub
  rw [Weighted.Hybrid.TinyTape.rowMass_nat]
  have n := tip_partition T large
  exact Rat.natCast_le_natCast.mpr (by omega)

theorem above_one (T : Tree) :
    aboveWeight T 1=(mass T.coreLabels (tipCount T):Rat) := by
  unfold aboveWeight above
  rw [rowMass_filter,←Weighted.Hybrid.TinyTape.rowMass_nat]
  apply rowMass_congr
  intro u _
  by_cases h : 1≤tipCount T u
  · simp [h]
  · have z : tipCount T u=0 := by omega
    simp [z]

private theorem local_weight_le (T : Tree) (u : Fin T.order) : tipCount T u≤T.size := by
  unfold tipCount withheldLeaves leafSpokes spokes Tree.size
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)

private theorem threshold_at (P : Nat→Prop) (B : Nat) (start : P 1) (stop : ¬P (B+1)) :
    ∃ k, 0<k ∧ k≤B ∧ P k ∧ ¬P (k+1) := by
  induction B with
  | zero => exact False.elim (stop start)
  | succ B ih =>
    by_cases q : P (B+1)
    · exact ⟨B+1,by omega,Nat.le_refl _,q,stop⟩
    · obtain ⟨k,kp,kB,pass,endB⟩ := ih q
      exact ⟨k,kp,by omega,pass,endB⟩

theorem threshold_exists (F : Family b) (cap : Nat) (t : Rat) (t0 : 0<t)
    (b0 : 0<b) (maxGuest : ∀ i,(F i).size≤cap)
    (leafRoom : ∀ i,((1:Rat)/20*t)≤(mass (F i).coreLabels (tipCount (F i)):Rat)) :
    ∃ k,0<k ∧ k≤cap ∧ ((1:Rat)/20*t)*(b:Rat)≤aboveTotal F k ∧ aboveTotal F (k+1)<((1:Rat)/20*t)*(b:Rat) := by
  let q := ((1:Rat)/20*t)*(b:Rat)
  have start : q≤aboveTotal F 1 := by
    change _≤rowMass (List.finRange b) _
    have fit := rowMass_le (List.finRange b) (fun _ => ((1:Rat)/20*t))
      (fun i => aboveWeight (F i) 1) (fun i _ => by rw [above_one]; exact leafRoom i)
    rwa [rowMass_const,List.length_finRange] at fit
  have no (i : Fin b) : above (F i) (cap+1)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have d := (above_mem _ _ _).mp hu
    have cap' := Nat.le_trans (local_weight_le (F i) u) (maxGuest i)
    omega
  have zero : aboveTotal F (cap+1)=0 := by
    unfold aboveTotal
    rw [rowMass_congr _ _ (fun _ => 0) (fun i _ => by simp [aboveWeight,no,rowMass])]
    rw [rowMass_const,Rat.zero_mul]
  have q0 : 0<q :=
    Rat.mul_pos (Rat.mul_pos (by decide +kernel) t0) (Rat.natCast_pos.mpr b0)
  have last : ¬q≤aboveTotal F (cap+1) := by rw [zero]; exact Rat.not_le.mpr q0
  obtain ⟨k,k0,kcap,here,away⟩ := threshold_at (fun k => q≤aboveTotal F k) cap start last
  exact ⟨k,k0,kcap,here,Rat.not_le.mp away⟩

def qualifying (F : Family b) (t : Rat) (k : Nat) : List (Fin b) :=
  (List.finRange b).filter (fun i => decide (((1:Rat)/50*t)≤aboveWeight (F i) k))

theorem qualifying_nd (F : Family b) (t : Rat) (k : Nat) : (qualifying F t k).Nodup :=
  (List.nodup_finRange _).filter _

theorem qualifying_mem (F : Family b) (t : Rat) (k : Nat) (i : Fin b) :
    i∈qualifying F t k↔((1:Rat)/50*t)≤aboveWeight (F i) k := by simp [qualifying]

theorem qualifying_enough (F : Family b) (t : Rat) (t0 : 0<t) (b0 : 0<b) (k : Nat)
    (large : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*t)
    (stock : ((1:Rat)/20*t)*(b:Rat)≤aboveTotal F k) :
    b≤50*(qualifying F t k).length := by
  let L := (List.finRange b)
  let Q := qualifying F t k
  let R := L.filter (fun i => !decide (((1:Rat)/50*t)≤aboveWeight (F i) k))
  have hi : rowMass Q (fun i => aboveWeight (F i) k)≤(101:Rat)/100*t*(Q.length:Rat) := by
    rw [←rowMass_const]
    exact rowMass_le _ _ _ (fun i _ => Rat.le_trans (above_size (F i) k (large i)) (upper i))
  have lo : rowMass R (fun i => aboveWeight (F i) k)≤((1:Rat)/50*t)*(R.length:Rat) := by
    rw [←rowMass_const]
    apply rowMass_le
    intro i hi
    have s := (List.mem_filter.mp hi).2
    by_cases h : ((1:Rat)/50*t)≤aboveWeight (F i) k
    · simp [h] at s
    · exact Rat.le_of_lt (Rat.not_le.mp h)
  have hR : (R.length:Rat)≤(b:Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.le_trans (List.length_filter_le _ _) (by simp [L]))
  have ee : aboveTotal F k=rowMass Q (fun i => aboveWeight (F i) k)+
      rowMass R (fun i => aboveWeight (F i) k) :=
    rowMass_partition L (fun i => decide (((1:Rat)/50*t)≤aboveWeight (F i) k)) _
  apply Classical.byContradiction
  intro h
  change ¬b≤50*Q.length at h
  have short : (Q.length:Rat)≤(1:Rat)/50*(b:Rat) := by
    have count : 50*Q.length≤b := by omega
    have s := Rat.natCast_le_natCast.mpr count
    push_cast at s
    apply Rat.le_of_mul_le_mul_left _ (by decide : (0:Rat)<50)
    rw [←Rat.mul_assoc,show (50:Rat)*(1/50)=1 by decide +kernel,Rat.one_mul]
    exact s
  have c : 0≤(101:Rat)/100*t :=
    Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt t0)
  have hh := Rat.le_trans hi (Rat.mul_le_mul_of_nonneg_left short c)
  have ll := Rat.le_trans lo (Rat.mul_le_mul_of_nonneg_left hR
    (Rat.le_of_lt (Rat.mul_pos (by decide +kernel) t0)))
  have bound : aboveTotal F k≤(201:Rat)/5000*(t*(b:Rat)) := by
    rw [ee]
    have inequality : rowMass Q (fun i => aboveWeight (F i) k)+
        rowMass R (fun i => aboveWeight (F i) k)≤
        101/100*t*(1/50*(b:Rat))+(1/50*t)*(b:Rat) := by grind
    apply Rat.le_trans inequality
    have p : (101:Rat)/100*t*(1/50*(b:Rat))=((101:Rat)/100*(1/50))*(t*(b:Rat)) := by
      have middle : t*(1/50*(b:Rat))=(1:Rat)/50*(t*(b:Rat)) := by
        rw [←Rat.mul_assoc,Rat.mul_comm t,Rat.mul_assoc]
      rw [Rat.mul_assoc _ t _,middle,←Rat.mul_assoc]
    have q : ((1:Rat)/50*t)*(b:Rat)=1/50*(t*(b:Rat)) := Rat.mul_assoc _ _ _
    rw [p,q,←Rat.add_mul]
    rw [show (101:Rat)/100*(1/50)+1/50=201/5000 by decide +kernel]
    exact Rat.le_refl
  have pos : 0<t*(b:Rat) := Rat.mul_pos t0 (Rat.natCast_pos.mpr b0)
  have strict : (201:Rat)/5000*(t*(b:Rat))<(1:Rat)/20*(t*(b:Rat)) :=
    Rat.mul_lt_mul_of_pos_right (by decide +kernel) pos
  have l : ((1:Rat)/20*t)*(b:Rat)=(1:Rat)/20*(t*(b:Rat)) := Rat.mul_assoc _ _ _
  rw [l] at stock
  exact Rat.not_le.mpr strict (Rat.le_trans stock bound)

/-- A genuine fully seeded diffuse block, with the original integer
weight threshold and the distinct original guests selected from it. -/
structure Prepared (F : Family b) (t ρ : Rat) where
  threshold : Nat
  positive : 0<threshold
  thresholdCap : (threshold:Rat)≤2*ρ*t
  strictAbove : aboveTotal F (threshold+1)<((1:Rat)/20*t)*(b:Rat)
  labels : Labels b
  selected : ∀ o,labels.name o∈qualifying F t threshold
  design : OwnerDesign b
  supply : IndependentSupply (fun o => F (labels.name o))
  supplyCandidates : ∀ o,(supply.sites o).Sublist (above (F (labels.name o)) threshold)

theorem prepare_threshold (F : Family b) (cap : Nat) (t ρ : Rat) (t0 : 0<t)
    (ρ0 : 0≤ρ) (ρtiny : ρ≤(1:Rat)/400000) (bLarge : ownerCutoff≤b)
    (large : ∀ i,2≤(F i).size) (maxGuest : ∀ i,(F i).size≤cap)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*t)
    (smallCore : ∀ i,((1:Rat)/20*t)+((F i).coreGraph.edges.length:Rat)≤((F i).size:Rat))
    (weightMax : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t) :
    ∃ C : Prepared F t ρ, ((1:Rat)/20*t)*(b:Rat)≤aboveTotal F C.threshold := by
  have b0 : 0<b := by unfold ownerCutoff at bLarge; omega
  have leafRoom (i : Fin b) : ((1:Rat)/20*t)≤(mass (F i).coreLabels (tipCount (F i)):Rat) := by
    have exact := congrArg (fun y : Nat => (y:Rat)) (tip_partition (F i) (large i))
    push_cast at exact
    have p := smallCore i
    grind
  obtain ⟨k,k0,_,pass,stop⟩ := threshold_exists F cap t t0 b0 maxGuest leafRoom
  have kCap : (k:Rat)≤2*ρ*t := by
    apply Classical.byContradiction
    intro h
    have no (i : Fin b) : above (F i) k=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u um
      have r := (above_mem _ _ _).mp um
      exact h (Rat.le_trans (Rat.natCast_le_natCast.mpr r.2) (weightMax i u r.1))
    have zero : aboveTotal F k=0 := by
      unfold aboveTotal
      rw [rowMass_congr _ _ (fun _ => 0) (fun i _ => by simp [aboveWeight,no,rowMass])]
      rw [rowMass_const,Rat.zero_mul]
    rw [zero] at pass
    exact Rat.not_le.mpr (Rat.mul_pos (Rat.mul_pos (by decide +kernel) t0) (Rat.natCast_pos.mpr b0)) pass
  let Q := qualifying F t k
  have enough : b/100≤Q.length := by
    have h := qualifying_enough F t t0 b0 k large upper pass
    change b≤50*Q.length at h
    omega
  let A := Labels.ofList Q (qualifying_nd F t k) enough
  have selected (o : Fin (b/100)) : A.name o∈Q :=
    Labels.listed Q (qualifying_nd F t k) enough o
  let U (o : Fin (b/100)) := above (F (A.name o)) k
  have uNd (o : Fin (b/100)) : (U o).Nodup := above_nd _ _
  have uBig (o : Fin (b/100)) : 4000≤(U o).length :=
    owner_weight_inventory ρ t ρ0 ρtiny t0
      (fun u um => weightMax _ _ ((above_mem _ _ _).mp um).1)
      ((qualifying_mem F t k (A.name o)).mp (selected o))
  let root (o : Fin (b/100)) : Fin (F (A.name o)).order := ⟨0,(F _).nonempty⟩
  obtain ⟨D⟩ := owner_design b bLarge
  exact ⟨⟨k,k0,kCap,stop,A,selected,D,IndependentSupply.from_candidates root U uNd uBig,
    candidates_preserved root U uNd uBig⟩,pass⟩

theorem prepare (F : Family b) (cap : Nat) (t ρ : Rat) (t0 : 0<t)
    (ρ0 : 0≤ρ) (ρtiny : ρ≤(1:Rat)/400000) (bLarge : ownerCutoff≤b)
    (large : ∀ i,2≤(F i).size) (maxGuest : ∀ i,(F i).size≤cap)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*t)
    (smallCore : ∀ i,((1:Rat)/20*t)+((F i).coreGraph.edges.length:Rat)≤((F i).size:Rat))
    (weightMax : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t) :
    Nonempty (Prepared F t ρ) := by
  obtain ⟨C,_⟩ := prepare_threshold F cap t ρ t0 ρ0 ρtiny bLarge large maxGuest upper smallCore weightMax
  exact ⟨C⟩

namespace Prepared
variable {F : Family b} {t ρ : Rat} (C : Prepared F t ρ)

def owners : Fin b→List (Fin b) := C.labels.roster C.design

noncomputable def initial : State F := C.labels.initial C.design C.supply

theorem safe_start : C.initial.Protected C.owners ∧ C.initial.Reserved ∧
    C.initial.DistinctOriginal ∧ C.initial.used.edges=[] :=
  ⟨C.labels.initial_protected C.design C.supply,
    C.labels.initial_reserved C.design C.supply,
    C.labels.initial_distinct_original C.design C.supply,rfl⟩

theorem initial_core (i : Fin b) (u : Fin (F i).order) (live : u∈C.initial.live i) :
    u∈(F i).coreLabels ∧ C.threshold≤tipCount (F i) u := by
  by_cases own : ∃ o,C.labels.name o=i
  · obtain ⟨o,rfl⟩ := own
    change u∈(C.labels.initial C.design C.supply).live (C.labels.name o) at live
    rw [C.labels.initial_live C.design C.supply] at live
    have supply := (List.take_sublist _ _).subset live
    exact (above_mem _ _ _).mp ((C.supplyCandidates o).subset supply)
  · have no : i∉C.labels.all := fun h => own ((C.labels.all_iff i).mp h)
    have empty := C.labels.initial_other C.design C.supply i no
    change u∈(C.labels.initial C.design C.supply).live i at live
    rw [empty] at live
    exact False.elim (List.not_mem_nil live)

theorem original_owner_site (i x : Fin b) (role : i∈C.owners x) :
    ∃ u∈C.initial.live i,(C.initial.placement i).image u=x ∧
      C.threshold≤tipCount (F i) u := by
  obtain ⟨u,live,there⟩ := C.labels.initial_site_at C.design C.supply i x role
  exact ⟨u,live,there,(C.initial_core i u live).2⟩
end Prepared

end BHPT.SmallCore.DiffuseOwner
