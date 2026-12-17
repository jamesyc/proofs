module
public import BHPT.SmallCoreDiffuseLowerMass

@[expose] public section

/-! Bind the deterministic least-load allocation to the same native
rooted prefix. Only the destination cell changes; task IDs never do. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory
open MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {t ρ : Rat} {C : Prepared F t ρ} {T R : Nat}

private theorem list_series {α : Type} (L : List α) (w : α→Nat) :
    Series (fun i : Fin L.length => w (L.get i))=mass L w := by
  unfold Series mass
  change (List.ofFn (w ∘ fun i : Fin L.length => L[i.val])).sum=_
  rw [←List.map_ofFn,List.ofFn_getElem]

/-- Assign one cell to each actual source ID of a duplicate-free list.
The least-load allocation's indexed bill is exposed on those IDs. -/
private theorem real_pool_split {α : Type} [DecidableEq α] (L : List α) (nd : L.Nodup)
    (w : α→Nat) (M : Nat) (small : ∀ u∈L,w u≤M) :
    ∃ p : α→Fin 21, ∀ j,
      21*mass L (fun u => if p u=j then w u else 0) ≤ mass L w+21*M := by
  obtain ⟨a,h⟩ := balanced_pool_counts (p:=20) L w M small
  let addr (u : α) : Fin 21 := if r : L.idxOf u<L.length then a ⟨L.idxOf u,r⟩ else 0
  refine ⟨addr,fun j => ?_⟩
  have eq (i : Fin L.length) : addr (L.get i)=a i := by
    have fit := List.idxOf_lt_length_of_mem (List.get_mem L i)
    have recovery := List.getElem_idxOf fit
    have exact := nd.eq_of_getElem_eq fit i.isLt recovery
    unfold addr
    rw [dite_eq_left fit]
    exact congrArg a (Fin.ext exact)
  have con : binLoad (fun i => w (L.get i)) a j =
      mass L (fun u => if addr u=j then w u else 0) := by
    unfold binLoad
    rw [←list_series L (fun u => if addr u=j then w u else 0)]
    have e : (fun i : Fin L.length => if a i=j then w (L.get i) else 0)=
        (fun i : Fin L.length => if addr (L.get i)=j then w (L.get i) else 0) := by
      funext i
      rw [eq i]
    rw [e]
  rw [←con]
  exact (h j).2

private def pileCap (ρ t : Rat) : Nat := ((2*ρ*t).floor).toNat

private theorem pile_floor (ρ t : Rat) (ρ0 : 0≤ρ) (t0 : 0≤t) :
    (pileCap ρ t:Rat)≤2*ρ*t := by
  let z := 2*ρ*t
  have z0 : 0≤z := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) ρ0) t0
  have f0 : 0≤z.floor := Rat.le_floor_iff.mpr (by simpa using z0)
  change (z.floor.toNat:Rat)≤z
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  exact Rat.floor_le z

private theorem pile_fits (ρ t : Rat) (n : Nat) (cap : (n:Rat)≤2*ρ*t) :
    n≤pileCap ρ t := by
  have g : (n:Int)≤(2*ρ*t).floor := (Rat.le_floor_iff).mpr
    (by simpa only [Rat.intCast_natCast] using cap)
  change n≤(2*ρ*t).floor.toNat
  omega

theorem plan_balanced (A : Plan C 21 T R) (t0 : 0<t) (ρ0 : 0<ρ)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t) :
    ∃ B : Plan C 21 T R,B.root=A.root ∧ B.sites=A.sites ∧ B.goodList=A.goodList ∧
      ∀ i j, 21*rowMass (B.goodList i) (fun u => if B.pool i u=j then (tipCount (F i) u:Rat) else 0)≤
        rowMass (B.goodList i) (fun u => (tipCount (F i) u:Rat)) + 21*(2*ρ*t) := by
  have chosen (i : Fin b) := real_pool_split (A.goodList i) ((A.prefix_nd i).filter _)
    (tipCount (F i)) (pileCap ρ t) (fun u h =>
      pile_fits ρ t _ (tip i u (A.prefix_core i u (List.mem_filter.mp h).1).1))
  let poolMap := fun i => Classical.choose (chosen i)
  let B : Plan C 21 T R := ⟨A.root,poolMap,A.sites,A.genuine,A.sampleMass⟩
  refine ⟨B,rfl,rfl,rfl,?_⟩
  intro i j
  have le := (Classical.choose_spec (chosen i)) j
  have cast := Rat.natCast_le_natCast.mpr le
  push_cast at cast
  rw [←Weighted.Hybrid.TinyTape.rowMass_nat,←Weighted.Hybrid.TinyTape.rowMass_nat] at cast
  have simplify : rowMass (A.goodList i) (fun x => ((if poolMap i x=j then tipCount (F i) x else 0):Nat)) =
    rowMass (A.goodList i) (fun x => if poolMap i x=j then (tipCount (F i) x:Rat) else 0) := by
    apply rowMass_congr
    intro u _
    by_cases e : poolMap i u=j <;> simp [e]
  change 21*rowMass (A.goodList i) (fun x => ((if poolMap i x=j then tipCount (F i) x else 0):Nat))≤_ at cast
  rw [simplify] at cast
  have small := Rat.mul_le_mul_of_nonneg_left (pile_floor ρ t (Rat.le_of_lt ρ0) (Rat.le_of_lt t0))
    (by decide +kernel : (0:Rat)≤21)
  exact Rat.le_trans cast (Rat.add_le_add_left.mpr small)

theorem cell_mass_identity (A : Plan C 21 T R) (t0 : 0<t) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (i : Fin b) (j : Fin 21) :
    SampleFactorial.siteMass (A.scaledReads ρ0) i j =
      rowMass (A.goodList i) (fun u => if A.pool i u=j then (tipCount (F i) u:Rat) else 0)/(2*ρ*t) := by
  let scale := scaleSite (b:=b) (p:=21) (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0)
  let w (k : Fin b) (u : Fin (F k).order) : Rat :=
    if A.pool k u=j then (tipCount (F k) u:Rat)/(2*ρ*t) else 0
  have total (k : Fin b) : rowMass ((A.sites k).map (A.task k))
      (fun s => if (scale s.read).guest=i ∧ (scale s.read).pool=j then (scale s.read).weight else 0) =
      if k=i then rowMass (A.goodList k) (w k) else 0 := by
    rw [rowMass_map]
    by_cases e : k=i
    · subst k
      rw [ite_eq_left rfl,goodList,rowMass_filter]
      apply rowMass_congr
      intro u um
      have actual := A.plan_scaled_weight t0 ρ0 ρtiny tip _ ((A.task_iff _).mpr ⟨i,u,um,rfl⟩)
      change (scale (A.task i u).read).weight=_ at actual
      change (if i=i ∧ A.pool i u=j then (scale (A.task i u).read).weight else 0)=_
      rw [actual]
      by_cases yes : SiteInventory.good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=true
      · simp [task,sampleTask,read,yes,w,show (1:Fin 3)≠0 by decide]
      · have no := Bool.eq_false_iff.mpr yes
        simp only [task,sampleTask,read,no,w,show (1:Fin 3)≠0 by decide,ite_false,
          ite_true,true_and, Bool.false_eq_true, Rat.natCast_ofNat]
        by_cases use : A.pool i u=j <;> simp [use,Rat.div_def]
    · rw [ite_eq_right e]
      exact (rowMass_congr _ _ (fun _ => 0) (fun u _ => by
        change (if k=i ∧ A.pool k u=j then _ else (0:Rat))=0
        simp [e])).trans (by rw [rowMass_const,Rat.zero_mul])
  unfold SampleFactorial.siteMass scaledReads
  rw [rowMass_map,rowMass_map,tasks,SampleFactorial.rowMass_flatMap,rowMass_congr _ _ _ (fun k _ => total k)]
  let v : Rat := rowMass (A.goodList i) (w i)
  have replace (k : Fin b) (_ : k∈List.finRange b) :
      (if k=i then rowMass (A.goodList k) (w k) else 0)=(if i=k then v else 0) := by
    by_cases h : k=i
    · subst k; simp [v]
    · have ne : i≠k := fun h' => h h'.symm
      simp [h,ne]
  rw [rowMass_congr _ _ _ replace,rowMass_point _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,ite_true]
  let a := (2*ρ*t)⁻¹
  change rowMass (A.goodList i) (w i) = rowMass (A.goodList i) _ * a
  rw [rowMass_congr _ _ (fun z => a*(if A.pool i z=j then (tipCount (F i) z:Rat) else 0))
    (fun z _ => by by_cases e : A.pool i z=j <;> simp [w,e,a,Rat.div_def,Rat.mul_comm]),
    rowMass_scale,Rat.mul_comm]

private theorem cell_budget_factor {b : Nat} (large : 1000000≤b) (j : Fin 21) :
    (10001:Rat)/10000 ≤ (1001:Rat)/1000 * 21 * (cellSize b j:Rat)/(b:Rat) := by
  have jb := j.isLt
  have ge : b≤21*cellSize b j+20 := by unfold cellSize; omega
  have bg := Rat.natCast_le_natCast.mpr ge
  have mg := Rat.natCast_le_natCast.mpr large
  have bp : 0<(b:Rat) := by grind
  push_cast at bg
  apply Rat.le_of_mul_le_mul_right _ bp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  grind

theorem balanced_scaled_cells_both (A : Plan C 21 T R) (t0 : 0<t) (ρ0 : 0<ρ)
    (ρfew : ρ≤sampleAlpha/1000000) (large : 1000000≤b)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (mass : ∀ i,rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*t) :
    ∃ B : Plan C 21 T R,B.goodList=A.goodList ∧
      (∀ i j, 21*rowMass (B.goodList i) (fun u => if B.pool i u=j then (tipCount (F i) u:Rat) else 0)≤
        rowMass (B.goodList i) (fun u => (tipCount (F i) u:Rat)) + 21*(2*ρ*t)) ∧
      ∀ i j,SampleFactorial.siteMass (B.scaledReads ρ0) i j≤
        (1001:Rat)/1000*expansionMass ρ*(cellSize b j:Rat)/(b:Rat) := by
  obtain ⟨B,_,_,same,bal⟩ := A.plan_balanced t0 ρ0 tip
  refine ⟨B,same,bal,?_⟩
  intro i j
  let a := sampleAlpha
  let c := 2*ρ
  let u := rowMass (B.goodList i) (fun u => if B.pool i u=j then (tipCount (F i) u:Rat) else 0)
  let q := (cellSize b j:Rat)
  have ct : 0<c*t := Rat.mul_pos (Rat.mul_pos (by decide +kernel) ρ0) t0
  have bpos : 0<(b:Rat) := Rat.natCast_pos.mpr (by omega)
  have ap : 0<a := by decide +kernel
  have m := mass i
  rw [←same] at m
  have old := bal i j
  change 21*u≤_+21*(c*t) at old
  change _<(a+c)*t at m
  have debt := Rat.mul_le_mul_of_nonneg_right ρfew (Rat.le_of_lt t0)
  have target : 21*u≤(10001:Rat)/10000*a*t := by
    change 21*u≤_ at old
    unfold c at old m
    change ρ*t ≤ _ at debt
    change 21*u≤(10001:Rat)/10000*sampleAlpha*t
    grind
  have qbal := cell_budget_factor large j
  change _≤(1001:Rat)/1000*21*q/(b:Rat) at qbal
  have fit := Rat.mul_le_mul_of_nonneg_right qbal (Rat.le_of_lt (Rat.mul_pos ap t0))
  have rb : ρ≤(1:Rat)/2 := Rat.le_trans ρfew (by decide +kernel)
  rw [B.cell_mass_identity t0 ρ0 rb tip]
  change u/(c*t)≤(1001:Rat)/1000*(a/c)*q/(b:Rat)
  apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<21)
  apply Rat.le_of_mul_le_mul_right _ ct
  have cancel : (a/c)*(c*t)=a*t := by
    rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide +kernel) ρ0))]
  calc
    (u/(c*t)*21)*(c*t) = 21*u := by
      rw [Rat.mul_comm (u/(c*t)),Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt ct)]
    _ ≤ (10001:Rat)/10000*(a*t) := by rw [←Rat.mul_assoc]; exact target
    _ ≤ ((1001:Rat)/1000*21*q/(b:Rat))*(a*t) := fit
    _ = ((1001:Rat)/1000*(a/c)*q/(b:Rat)*21)*(c*t) := by
      rw [←cancel]
      simp only [Rat.div_def]
      grind

theorem balanced_scaled_cells (A : Plan C 21 T R) (t0 : 0<t) (ρ0 : 0<ρ)
    (ρfew : ρ≤sampleAlpha/1000000) (large : 1000000≤b)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (mass : ∀ i,rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*t) :
    ∃ B : Plan C 21 T R,B.goodList=A.goodList ∧
      ∀ i j,SampleFactorial.siteMass (B.scaledReads ρ0) i j≤
        (1001:Rat)/1000*expansionMass ρ*(cellSize b j:Rat)/(b:Rat) := by

  obtain ⟨B,same,_,cost⟩ := A.balanced_scaled_cells_both t0 ρ0 ρfew large tip mass
  exact ⟨B,same,cost⟩

open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools
open PaperPressure

/-- The actual balanced sample schedule expands on the very same host
mask and chronological trace. This is the coupled diffuse §2.2 result
for the two checked sample/bad-degree guards, not the block finish. -/
theorem native_diffuse_sample_expands (A : Plan C 21 T R)
    (t0 : 0<t) (ρ0 : 0<ρ) (ρfew : ρ≤sampleAlpha/1000000) (large : 1000000≤b)
    (T0 : 0<T) (big : 1000000≤R) (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (mass : ∀ i,sampleAlpha*t≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*t)
    (n Q d k : Nat) (Q0 : 0<Q) (d0 : 200000≤d)
    (order : originalGrowingOrder (22*d) Q≤n) (cells : 2*(n/(2*Q))≤22*b)
    (rank : k≤8*(n.log2.log2+2)) (W : Fin 21→WeightBook b)
    (ζ : Rat) (ζ0 : 0≤ζ) (smallζ : ζ≤sigma/1000000000)
    (room : ∀ j : Fin 21,(44:Rat)≤ζ*ζ*(cellSize b j:Rat))
    (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (micro : ∀ j,1000*R^100*T≤cellSize b j) :
    ∃ B : Plan C 21 T R,B.goodList=A.goodList ∧
      ∃ ω∈Coins.outcomes (tape b b),∃ xs E,
        Trace (layout b (by omega) (project ω)) (.owners C.owners)
          (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) B.tasks xs E ∧
        ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
          (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
          (SampleFactorial.originalHits (B.scaledReads ρ0) xs I (SampleFactorial.complementary Y)).sum := by
  obtain ⟨B,same,bal⟩ := A.balanced_scaled_cells t0 ρ0 ρfew large tip (fun i => (mass i).2)
  have ρlim : ρ≤(1:Rat)/2000 := Rat.le_trans ρfew (by decide +kernel)
  obtain ⟨ω,live,_,small,lf,rect,_,run,physical,paid⟩ :=
    B.mask_and_native_sample n Q d k (by omega) Q0 d0 order cells rank W ζ ζ0 room eps
      t0 big T0 ρlim coreCap tip micro
  have ρexp : ρ≤sampleAlpha/5120 := Rat.le_trans ρfew (by decide +kernel)
  have orig (i : Fin b) := mass i
  simp only [←same] at orig
  obtain ⟨xs,hit,expands⟩ :=
    B.expansion_from_native_cell_budget ρ0 t0 ρexp tip orig _ run physical sigma ζ
      (by decide +kernel) ζ0 smallζ (by omega) small lf
      (fun i j => by rw [pool_exact]; exact bal i j) rect
  obtain ⟨E,tr⟩ := paid xs hit
  exact ⟨B,same,ω,live,xs,E,tr,expands⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
