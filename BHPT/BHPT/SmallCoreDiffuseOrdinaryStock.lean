module
public import BHPT.SmallCoreDiffuseCompensation

@[expose] public section

/-! The ordinary stock consists of *all* later good low-weight sites
of nonowner guests. Price its entire complement in original IDs. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}

abbrev w (F : Family b) (i : Fin b) (u : Fin (F i).order) : Rat := (tipCount (F i) u:Rat)

noncomputable def ordinarySites (A : Plan C 21 T R) (i : Fin b) : List (Fin (F i).order) :=
  let t := exactMean F
  (order (F i) (A.root i) (C.initial.live i)).filter (fun u =>
    decide (i∉C.labels.all ∧ u∉A.sites i ∧ tipCount (F i) u≤C.threshold) &&
      good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u)

theorem ordinary_core (A : Plan C 21 T R) (i : Fin b) (u : Fin (F i).order)
    (hm : u∈A.ordinarySites i) : u∈(F i).coreLabels :=
  (order_iff _ _ _ _ |>.mp (List.mem_filter.mp hm).1).1

private theorem ordinary_nd (A : Plan C 21 T R) (i : Fin b) : (A.ordinarySites i).Nodup :=
  (order_distinct _ _ _).filter _

private theorem bad_local (A : Plan C 21 T R) (t0 : 0<exactMean F) (T0 : 0<T)
    (huge : (1000:Rat)≤(R:Rat)^4) (i : Fin b)
    (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F) (size : 2≤(F i).size)
    (coreCap : (F i).coreCount≤T) :
    rowMass (bad (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4)) (w F i)≤
      (4:Rat)/1000*exactMean F := by
  let t := exactMean F
  let d := (t/(T:Rat))
  let L := bad (F i) (A.root i) (C.initial.live i) d ((R:Rat)^4)
  let z := rowMass L (w F i)
  obtain ⟨x,xc⟩ := core_root (F i) size
  have vert := (F i).core_edge_count xc
  have ec : ((F i).coreGraph.edges.length:Rat)≤(T:Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have d0 : 0≤d := Rat.mul_nonneg (Rat.le_of_lt t0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr T0)))
  have leash := Rat.mul_le_mul_of_nonneg_left ec d0
  change t/(T:Rat)*_≤t/(T:Rat)*(T:Rat) at leash
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr T0))] at leash
  have fee := bad_weight_charge (F i) (A.root i) (C.initial.live i) d ((R:Rat)^4) d0
  have sum := congrArg (fun n : Nat => (n:Rat)) (tip_partition (F i) size)
  push_cast at sum
  have nn := Rat.natCast_nonneg (a:=(F i).coreGraph.edges.length)
  have zn := rowMass_le L (fun _ => 0) (w F i) (fun _ _ => Rat.natCast_nonneg)
  rw [rowMass_const,Rat.zero_mul] at zn
  have scale := Rat.mul_le_mul_of_nonneg_right huge zn
  change (R:Rat)^4*z≤d*(2*((F i).coreGraph.edges.length:Rat))+_ at fee
  change z≤(4:Rat)/1000*t
  unfold d at fee
  grind

private theorem ordinary_complement (A : Plan C 21 T R) (i : Fin b) :
    rowMass (F i).coreLabels (w F i) ≤
      rowMass (A.ordinarySites i) (w F i)+
      rowMass (A.goodList i) (w F i)+
      rowMass (bad (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4)) (w F i)+
      aboveWeight (F i) (C.threshold+1)+
      (if i∈C.labels.all then rowMass (F i).coreLabels (w F i) else 0) := by
  let t := exactMean F
  let flag := good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4)
  let In := fun u : Fin (F i).order => decide (u∉C.initial.live i)
  let O := fun u : Fin (F i).order => decide
    (i∉C.labels.all ∧ u∉A.sites i ∧ tipCount (F i) u≤C.threshold) && flag u
  let X := (F i).coreLabels
  let costs (u : Fin (F i).order) : Rat :=
    (if O u && In u then w F i u else 0) +
    (if decide (u∈A.sites i) && flag u then w F i u else 0) +
    (if (!flag u) && In u then w F i u else 0) +
    (if decide (C.threshold+1≤tipCount (F i) u) then w F i u else 0) +
    (if i∈C.labels.all then w F i u else 0)
  have line (u : Fin (F i).order) (um : u∈X) : w F i u≤costs u := by
    have w0 : 0≤w F i u := Rat.natCast_nonneg
    by_cases owner : i∈C.labels.all
    · simp [costs,owner]
      split <;> split <;> split <;> split <;> grind
    · have fs : u∉C.initial.live i := by
        intro live
        have empty := C.labels.initial_other C.design C.supply i owner
        change u∈(C.labels.initial C.design C.supply).live i at live
        rw [empty] at live
        exact List.not_mem_nil live
      have inp : In u=true := decide_eq_true fs
      by_cases f : flag u=true
      · by_cases s : u∈A.sites i
        · simp [costs,inp,f,s,owner]
          split <;> split <;> grind
        · by_cases lo : tipCount (F i) u≤C.threshold
          · have off : ¬C.threshold+1≤tipCount (F i) u := by omega
            simp [costs,inp,f,s,owner,O,lo,off,Rat.add_zero]
          · have hi : C.threshold+1≤tipCount (F i) u := by omega
            simp [costs,inp,f,s,owner,O,lo,hi,Rat.zero_add,Rat.add_zero]
      · have ff := Bool.eq_false_iff.mpr f
        simp [costs,inp,ff,owner,O,Rat.zero_add]
        split <;> grind
  have h := rowMass_le X (w F i) costs line
  unfold costs at h
  simp only [rowMass_add] at h
  rw [←rowMass_filter,←rowMass_filter,←rowMass_filter,←rowMass_filter] at h
  have uses : (order (F i) (A.root i) (C.initial.live i)).Perm (X.filter In) :=
    orderedForest_perm _ _ _
  have Oeq : rowMass (X.filter (fun u => O u && In u)) (w F i) =
      rowMass (A.ordinarySites i) (w F i) := by
    have aa := rowMass_perm (uses.filter O) (w F i)
    rw [List.filter_filter] at aa
    exact aa.symm
  have Geq : rowMass (X.filter (fun u => decide (u∈A.sites i) && flag u)) (w F i) =
      rowMass (A.goodList i) (w F i) := by
    apply rowMass_perm
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _ |>.filter _)
      ((A.prefix_nd i).filter _)).mpr
    intro u
    change u∈X.filter _↔u∈(A.sites i).filter flag
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun v => v.2,fun v => ⟨(A.prefix_core i u v.1).1,v⟩⟩
  have Beq : rowMass (X.filter (fun u => !flag u && In u)) (w F i) =
      rowMass (bad (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4)) (w F i) := by
    have aa := rowMass_perm (uses.filter (fun u => !flag u)) (w F i)
    rw [List.filter_filter] at aa
    exact aa.symm
  have ow : rowMass X (fun u => if i∈C.labels.all then w F i u else 0) =
       (if i∈C.labels.all then rowMass X (w F i) else 0) := by
    by_cases e : i∈C.labels.all <;> simp [e,rowMass_const,Rat.zero_mul]
  rw [Oeq,Geq,Beq,ow] at h
  exact h

private theorem debit_arithmetic {v o s d a y c l : Rat} (v0 : 0≤v)
    (join : l+c=v) (comp : l≤o+s+d+a+y)
    (cf : c≤(1:Rat)/1000*v) (bf : d≤(4:Rat)/1000*v)
    (sf : s≤((2:Rat)/10000000000)*v) (pf : a<(1:Rat)/20*v)
    (yf : y≤(101:Rat)/10000*v) : (93:Rat)/100*v≤o := by
  have total : a+y+d+s+c≤((((1:Rat)/20*v+101/10000*v)+4/1000*v)+2/10000000000*v)+1/1000*v := by grind
  have fee : ((((1:Rat)/20*v+101/10000*v)+4/1000*v)+2/10000000000*v)+1/1000*v≤
      (7:Rat)/100*v := by
    have fixed : (1:Rat)/20+101/10000+4/1000+2/10000000000+1/1000≤7/100 := by decide +kernel
    have q := Rat.mul_le_mul_of_nonneg_right fixed v0
    simpa only [Rat.add_mul] using q
  have paid := Rat.le_trans total fee
  grind

/-- More than .93 of the entire actual guest mean survives all five
deductions. No favorable subfamily is selected. -/
theorem ordinary_total_survives (A : Plan C 21 T R) (t0 : 0<exactMean F) (b0 : 0<b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T) :
    (93:Rat)/100*(b:Rat)*exactMean F≤rowMass (List.finRange b)
      (fun i => rowMass (A.ordinarySites i) (w F i)) := by
  let t := exactMean F
  let I := List.finRange b
  let leaf := fun i => rowMass (F i).coreLabels (w F i)
  let core := fun i => ((F i).coreGraph.edges.length:Rat)
  let ordinary := fun i => rowMass (A.ordinarySites i) (w F i)
  let sample := fun i => rowMass (A.goodList i) (w F i)
  let badSite := fun i => rowMass (bad (F i) (A.root i) (C.initial.live i)
    (t/(T:Rat)) ((R:Rat)^4)) (w F i)
  let largePile := fun i => aboveWeight (F i) (C.threshold+1)
  let owners := fun i => if i∈C.labels.all then leaf i else 0
  have full (i : Fin b) : leaf i+core i=((F i).size:Rat) := by
    have eq := congrArg (fun z : Nat => (z:Rat)) (tip_partition (F i) (size i))
    push_cast at eq
    rw [←Weighted.Hybrid.TinyTape.rowMass_nat] at eq
    exact eq
  have join : rowMass I leaf+rowMass I core=(b:Rat)*t := by
    rw [←rowMass_add,rowMass_congr _ _ (fun i => ((F i).size:Rat)) (fun i _ => full i),
      exact_mean_weights,←exact_mean_total F b0]
  have coreFee : rowMass I core≤t/1000*(b:Rat) := by
    have h := rowMass_le I core (fun _ => t/1000) (fun i _ => by
      have e := (F i).core_edge_count (Classical.choose_spec (core_root (F i) (size i)))
      have cap := few i
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr (by omega : (F i).coreGraph.edges.length≤T)) coreTiny)
    rw [rowMass_const,List.length_finRange] at h
    exact h
  have badFee : rowMass I badSite≤(4:Rat)/1000*t*(b:Rat) := by
    have q := rowMass_le I badSite (fun _ => (4:Rat)/1000*t)
      (fun i _ => A.bad_local t0 T0 huge i (upper i) (size i) (few i))
    rw [rowMass_const,List.length_finRange] at q
    exact q
  have sampleFee : rowMass I sample≤((2:Rat)/10000000000)*t*(b:Rat) := by
    have q := rowMass_le I sample (fun _ => ((2:Rat)/10000000000)*t) (fun i _ => A.sampleMass i)
    rw [rowMass_const,List.length_finRange] at q
    exact q
  have pileFee : rowMass I largePile<((1:Rat)/20*t)*(b:Rat) := C.strictAbove
  have ownerFee : rowMass I owners≤(101:Rat)/100*t*((b:Rat)/100) := by
    have perm : (I.filter (fun i => decide (i∈C.labels.all))).Perm C.labels.all :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) C.labels.all_nodup).mpr
        (fun i => by simp)
    have h : rowMass I owners=rowMass C.labels.all leaf := by
      unfold owners
      have f := rowMass_filter I (fun i => decide (i∈C.labels.all)) leaf
      simp only [decide_eq_true_eq] at f
      rw [←f,rowMass_perm perm]
    rw [h]
    have a := rowMass_le C.labels.all leaf (fun _ => (101:Rat)/100*t)
      (fun i _ => by
        have p := full i
        have c0 : 0≤core i := Rat.natCast_nonneg
        have x := upper i
        grind)
    rw [rowMass_const,C.labels.all_count] at a
    have card := PaperPressure.nat_div_le_rational b 100 (by decide)
    have r := Rat.mul_le_mul_of_nonneg_left card
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤101/100) (Rat.le_of_lt t0))
    exact Rat.le_trans a r
  have comp := rowMass_le I leaf (fun i => ordinary i+sample i+badSite i+largePile i+owners i)
    (fun i _ => A.ordinary_complement i)
  simp only [rowMass_add] at comp
  change (93:Rat)/100*(b:Rat)*t≤rowMass I ordinary
  rw [Rat.mul_assoc]
  have nn : 0≤(b:Rat)*t := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt t0)
  apply debit_arithmetic nn join comp
  · have eq : t/1000*(b:Rat)=(1:Rat)/1000*((b:Rat)*t) := by
      simp only [Rat.div_def,Rat.one_mul]
      grind
    rwa [eq] at coreFee
  · have eq (r : Rat) : r*t*(b:Rat)=r*((b:Rat)*t) := by grind
    rwa [eq] at badFee
  · have eq (r : Rat) : r*t*(b:Rat)=r*((b:Rat)*t) := by grind
    rwa [eq] at sampleFee
  · have eq (r : Rat) : r*t*(b:Rat)=r*((b:Rat)*t) := by grind
    rwa [eq] at pileFee
  · have eq : (101:Rat)/100*t*((b:Rat)/100)=((101:Rat)/10000)*((b:Rat)*t) := by
      have k : ((101:Rat)/100)*(100:Rat)⁻¹=101/10000 := by decide +kernel
      rw [Rat.div_def]
      calc
        _ = (((101:Rat)/100)*(100:Rat)⁻¹)*((b:Rat)*t) := by grind
        _ = _ := by rw [k]
    rwa [eq] at ownerFee

theorem original_pool_band {α : Type} [DecidableEq α] (L : List α) (nd : L.Nodup)
    (w : α→Nat) (M : Nat) (small : ∀ u∈L,w u≤M) :
    ∃ p : α→Fin 21, ∀ j,
      mass L w≤21*(mass L (fun u => if p u=j then w u else 0)+M) ∧
      21*mass L (fun u => if p u=j then w u else 0)≤mass L w+21*M := by
  obtain ⟨a,h⟩ := balanced_pool_counts (p:=20) L w M small
  let pool (u : α) : Fin 21 := if r : L.idxOf u<L.length then a ⟨L.idxOf u,r⟩ else 0
  have inverse (i : Fin L.length) : pool (L.get i)=a i := by
    have fit := List.idxOf_lt_length_of_mem (List.get_mem L i)
    have recovery := List.getElem_idxOf fit
    have exact := nd.eq_of_getElem_eq fit i.isLt recovery
    unfold pool
    rw [dite_eq_left fit]
    exact congrArg a (Fin.ext exact)
  refine ⟨pool,fun j => ?_⟩
  have cv : binLoad (fun i => w (L.get i)) a j =
      mass L (fun u => if pool u=j then w u else 0) := by
    unfold binLoad Series mass
    let f : α→Nat := fun u => if pool u=j then w u else 0
    change (List.ofFn (fun i => if a i=j then w (L.get i) else 0)).sum=(L.map f).sum
    have eq : (fun i : Fin L.length => if a i=j then w (L.get i) else 0) =
      (f ∘ fun i : Fin L.length => L[i.val]) := by
      funext i
      change _ = if pool (L.get i)=j then w (L.get i) else 0
      rw [inverse]
    rw [eq,←List.map_ofFn,List.ofFn_getElem]
  rw [←cv]
  exact h j

open MaskCoins.GlobalPools.CyclicCells

noncomputable def ordinaryMean (A : Plan C 21 T R) (pool : (i : Fin b)→Fin (F i).order→Fin 21)
    (j : Fin 21) : Rat :=
  rowMass (List.finRange b) (fun i => rowMass (A.ordinarySites i)
    (fun u => if pool i u=j then w F i u else 0)) / (cellSize b j:Rat)

private theorem ordinary_cell_arithmetic {b q : Nat} {t r h : Rat}
    (bLarge : 1000000≤b) (cell : 21*q≤b+20) (t0 : 0<t)
    (rsmall : r≤(1:Rat)/1000000)
    (enough : (93:Rat)/100*(b:Rat)*t ≤ 21*(h+2*r*t*(b:Rat))) :
    (92:Rat)/100*t*(q:Rat)≤h := by
  have tN := Rat.le_of_lt t0
  have shape := Rat.natCast_le_natCast.mpr cell
  push_cast at shape
  have bt := Rat.mul_le_mul_of_nonneg_right shape tN
  have mulbt := Rat.mul_le_mul_of_nonneg_left bt (by decide +kernel : (0:Rat)≤92/100)
  have br := Rat.natCast_le_natCast.mpr bLarge
  have brt := Rat.mul_le_mul_of_nonneg_right br tN
  have v0 : 0≤(b:Rat)*t := Rat.mul_nonneg Rat.natCast_nonneg tN
  have rr := Rat.mul_le_mul_of_nonneg_right rsmall v0
  grind

/-- Least-load assignment of the whole remaining ordinary native roster
supplies both the mean band used for compensation and the per-guest
cap needed for internal Hall, on one and the same assignment. -/
theorem ordinary_pools_paid_balanced (A : Plan C 21 T R) (t0 : 0<exactMean F) (large : 1000000≤b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/1000000)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ p : (i : Fin b)→Fin (F i).order→Fin 21,
      ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean p j ∧ A.ordinaryMean p j≤(11:Rat)/10*exactMean F ∧
        ∀ i, (mass (A.ordinarySites i) (fun u => if p i u=j then tipCount (F i) u else 0):Rat)≤
          (49:Rat)/1000*exactMean F ∧
         21*rowMass (A.ordinarySites i) (fun u => if p i u=j then w F i u else 0)≤
           rowMass (A.ordinarySites i) (w F i)+42*ρ*exactMean F := by
  let t := exactMean F
  let M : Nat := ((2*ρ*t).floor).toNat
  have hM : (M:Rat)≤2*ρ*t := by
    let z := 2*ρ*t
    have z0 : 0≤z := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt ρ0))
      (Rat.le_of_lt t0)
    have f0 : 0≤z.floor := Rat.le_floor_iff.mpr (by simpa using z0)
    change (z.floor.toNat:Rat)≤z
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
    exact Rat.floor_le z
  have fit (i : Fin b) (u : Fin (F i).order) (hm : u∈A.ordinarySites i) : tipCount (F i) u≤M := by
    have h := tip i u (A.ordinary_core i u hm)
    have g : (tipCount (F i) u:Int)≤(2*ρ*t).floor := (Rat.le_floor_iff).mpr
      (by simpa only [Rat.intCast_natCast] using h)
    change tipCount (F i) u≤(2*ρ*t).floor.toNat
    omega
  let has (i : Fin b) := original_pool_band (A.ordinarySites i) (A.ordinary_nd i) (tipCount (F i)) M (fit i)
  let pool := fun i => Classical.choose (has i)
  refine ⟨pool,?_⟩
  intro j
  let cell := fun i => rowMass (A.ordinarySites i) (fun u => if pool i u=j then w F i u else 0)
  let bulk := fun i => rowMass (A.ordinarySites i) (w F i)
  have budget (i : Fin b) : bulk i≤21*(cell i+(M:Rat)) := by
    have pre := Rat.natCast_le_natCast.mpr (((Classical.choose_spec (has i)) j).1)
    push_cast at pre
    rw [←Weighted.Hybrid.TinyTape.rowMass_nat,←Weighted.Hybrid.TinyTape.rowMass_nat] at pre
    have eq : rowMass (A.ordinarySites i)
        (fun x => ((if pool i x=j then tipCount (F i) x else 0):Nat))=cell i := by
      apply rowMass_congr
      intro u _
      by_cases e : pool i u=j <;> simp [e,w]
    change bulk i≤21*(rowMass (A.ordinarySites i)
        (fun x => ((if pool i x=j then tipCount (F i) x else 0):Nat))+(M:Rat)) at pre
    rwa [eq] at pre
  have sum := rowMass_le (List.finRange b) bulk (fun i => 21*(cell i+(M:Rat))) (fun i _ => budget i)
  rw [rowMass_scale,rowMass_add,rowMass_const,List.length_finRange] at sum
  have m := Rat.mul_le_mul_of_nonneg_right hM (Rat.natCast_nonneg (a:=b))
  have prev := A.ordinary_total_survives t0 (by omega) T0 coreTiny huge size upper few
  change (93:Rat)/100*(b:Rat)*t≤rowMass (List.finRange b) bulk at prev
  have total : (93:Rat)/100*(b:Rat)*t≤21*(rowMass (List.finRange b) cell+2*ρ*t*(b:Rat)) := by grind
  have cap : 21*cellSize b j≤b+20 := by
    unfold cellSize
    have r := Nat.div_mul_le_self (b+20-j.val) 21
    rw [Nat.mul_comm] at r
    omega
  have q := Rat.natCast_pos.mpr (cell_pos b (by omega) j)
  constructor
  · unfold ordinaryMean
    apply Rat.le_of_mul_le_mul_right _ q
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q)]
    exact ordinary_cell_arithmetic large cap t0 ρsmall total

  · have cost (i : Fin b) : 21*cell i≤bulk i+21*(M:Rat) := by
      have pre := Rat.natCast_le_natCast.mpr ((Classical.choose_spec (has i) j).2)
      push_cast at pre
      rw [←Weighted.Hybrid.TinyTape.rowMass_nat,←Weighted.Hybrid.TinyTape.rowMass_nat] at pre
      have eq : rowMass (A.ordinarySites i)
          (fun x => ((if pool i x=j then tipCount (F i) x else 0):Nat))=cell i := by
        apply rowMass_congr
        intro u _
        by_cases e : pool i u=j <;> simp [e,w]
      change 21*rowMass (A.ordinarySites i)
          (fun x => ((if pool i x=j then tipCount (F i) x else 0):Nat))≤bulk i+21*(M:Rat) at pre
      rwa [eq] at pre
    have top (i : Fin b) : bulk i≤(101:Rat)/100*t := by
      have fee := SiteInventory.mass_subset (A.ordinary_nd i) ((List.nodup_finRange _).filter _)
        (fun u hu => A.ordinary_core i u hu) (w F i) (fun _ _ => Rat.natCast_nonneg)
      change bulk i≤rowMass (F i).coreLabels (fun u => (tipCount (F i) u:Rat)) at fee
      rw [Weighted.Hybrid.TinyTape.rowMass_nat (F i).coreLabels] at fee
      have e := tip_partition (F i) (size i)
      have m : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
      exact Rat.le_trans fee (Rat.le_trans (Rat.natCast_le_natCast.mpr m) (upper i))
    have tErr := Rat.mul_le_mul_of_nonneg_right ρsmall (Rat.le_of_lt t0)
    have Mb : (M:Rat)≤(2:Rat)/1000000*t := by grind
    constructor
    · have all := rowMass_le (List.finRange b) (fun i => 21*cell i)
        (fun _ => (101:Rat)/100*t+21*(M:Rat)) (fun i _ => Rat.le_trans (cost i)
          (Rat.add_le_add_right.mpr (top i)))
      rw [rowMass_scale,rowMass_const,List.length_finRange] at all
      have lower : b≤21*cellSize b j+20 := by have a := j.isLt; unfold cellSize; omega
      have bc := Rat.natCast_le_natCast.mpr lower
      push_cast at bc
      have bcT := Rat.mul_le_mul_of_nonneg_right bc (Rat.le_of_lt t0)
      have bigQ : 40000≤cellSize b j := by omega
      have bigQT := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bigQ) (Rat.le_of_lt t0)
      have tb := Rat.mul_le_mul_of_nonneg_left Mb (Rat.natCast_nonneg (a:=b))
      have bm := Rat.mul_le_mul_of_nonneg_left Mb (by decide +kernel : (0:Rat)≤21)
      have debt : (b:Rat)*((101:Rat)/100*t+21*(M:Rat))≤(b:Rat)*((102:Rat)/100*t) := by
        apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
        grind
      unfold ordinaryMean
      apply Rat.le_of_mul_le_mul_right _ q
      rw [Rat.div_mul_cancel (Rat.ne_of_gt q)]
      rw [Rat.mul_comm ((101:Rat)/100*t+21*(M:Rat))] at all
      have paid := Rat.le_trans all debt
      change rowMass (List.finRange b) cell≤(11:Rat)/10*t*(cellSize b j:Rat)
      grind
    · intro i
      have h := cost i
      have k := top i
      have cap : cell i≤(49:Rat)/1000*t := by grind
      refine ⟨?_,show 21*cell i≤bulk i+42*ρ*t by grind⟩
      rw [←Weighted.Hybrid.TinyTape.rowMass_nat]
      suffices rowMass (A.ordinarySites i)
          (fun u => ((if pool i u=j then tipCount (F i) u else 0):Nat))=cell i by
        rw [this]
        exact cap
      apply rowMass_congr
      intro u _
      by_cases eq : pool i u=j <;> simp [eq,w]

theorem ordinary_pools_paid_joint (A : Plan C 21 T R) (t0 : 0<exactMean F) (large : 1000000≤b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/1000000)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ p : (i : Fin b)→Fin (F i).order→Fin 21,
      ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean p j ∧ A.ordinaryMean p j≤(11:Rat)/10*exactMean F ∧
        ∀ i, (mass (A.ordinarySites i) (fun u => if p i u=j then tipCount (F i) u else 0):Rat)≤
          (49:Rat)/1000*exactMean F := by
  obtain ⟨p,h⟩ := A.ordinary_pools_paid_balanced t0 large T0 coreTiny huge ρ0 ρsmall size upper few tip
  exact ⟨p,fun j => ⟨(h j).1,(h j).2.1,fun i => ((h j).2.2 i).1⟩⟩

/-- Least-load assignment of the whole remaining ordinary native roster
supplies the .92t per-cell input of the measured compensation. -/
theorem ordinary_pools_paid_band (A : Plan C 21 T R) (t0 : 0<exactMean F) (large : 1000000≤b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/1000000)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ p : (i : Fin b)→Fin (F i).order→Fin 21,
      ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean p j ∧ A.ordinaryMean p j≤(11:Rat)/10*exactMean F := by
  obtain ⟨p,band⟩ := A.ordinary_pools_paid_joint t0 large T0 coreTiny huge ρ0 ρsmall size upper few tip
  exact ⟨p,fun j => ⟨(band j).1,(band j).2.1⟩⟩

theorem ordinary_pools_pay (A : Plan C 21 T R) (t0 : 0<exactMean F) (large : 1000000≤b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/1000000)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ p : (i : Fin b)→Fin (F i).order→Fin 21,
      ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean p j := by
  obtain ⟨p,band⟩ := A.ordinary_pools_paid_band t0 large T0 coreTiny huge ρ0 ρsmall size upper few tip
  exact ⟨p,fun j => (band j).1⟩

open Weighted.Hybrid.TinyTape

/-- Supply the later selector's measured tilt from the actual sample
state and the independently earned native ordinary stock. -/
theorem paid_ordinary_tilt (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (tr : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (shape : Q.poolOf=label)
    (t0 : 0<exactMean F) (large : 1000000≤b)
    (T0 : 0<T) (coreTiny : (T:Rat)≤exactMean F/1000)
    (huge : (1000:Rat)≤(R:Rat)^4) (ρ0 : 0<ρ) (ρsmall : ρ≤(1:Rat)/1000000)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ p : (i : Fin b)→Fin (F i).order→Fin 21, ∃ V : TiltFamily b,
      (∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean p j) ∧
      ∀ j (u : Fin (cellSize b j)),
        A.ordinaryMean p j*(V j).weight u+sampledLoad 1 E 1 j u =
          A.ordinaryMean p j+sampledMean 1 A.tasks 1 j := by
  obtain ⟨pool,h⟩ := A.ordinary_pools_pay t0 large T0 coreTiny huge ρ0 ρsmall size upper few tip
  have tiny : ρ≤(1:Rat)/2000 := Rat.le_trans ρsmall (by decide +kernel)
  let V := A.measuredOrdinaryTilt tr shape (by omega) t0 T0 tiny few tip (A.ordinaryMean pool) h
  exact ⟨pool,V,h,fun j u =>
    A.measured_tilt_rejoins tr shape (by omega) t0 T0 tiny few tip (A.ordinaryMean pool) h j u⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
