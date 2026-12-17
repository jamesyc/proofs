module
public import BHPT.SmallCoreMaskGlobalPools
public import BHPT.SmallCoreBlockPressureReady

@[expose] public section

/-! The 21 residue cells on the actual host labels. The same cell
and mask make the local testing projection and physical palette. -/
namespace BHPT.SmallCore.MaskCoins.GlobalPools.CyclicCells
open SafePairs MaskGram Wide BlockEligibility
open SampleFactorial (PoolLayout)

def label {b : Nat} (x : Fin b) : Fin 21 := ⟨x.val%21,Nat.mod_lt _ (by decide)⟩

def cellSize (b : Nat) (j : Fin 21) : Nat := (b+20-j.val)/21

theorem cell_upper (b : Nat) (j : Fin 21) : cellSize b j≤b := by
  unfold cellSize
  have jhi := j.isLt
  omega

theorem cell_balanced (b : Nat) (large : 462≤b) (j : Fin 21) : b≤22*cellSize b j := by
  unfold cellSize
  have jhi := j.isLt
  omega

theorem cell_pos (b : Nat) (large : 462≤b) (j : Fin 21) : 0<cellSize b j := by
  have h := cell_balanced b large j
  omega

def location (b : Nat) (j : Fin 21) (u : Fin (cellSize b j)) : Fin b :=
  ⟨21*u.val+j.val,by
    have p := u.isLt
    have jhi := j.isLt
    unfold cellSize at p
    omega⟩

theorem location_injective (b : Nat) (j : Fin 21) {x y : Fin (cellSize b j)}
    (eq : location b j x=location b j y) : x=y := by
  have e := congrArg Fin.val eq
  simp only [location] at e
  exact Fin.ext (by omega)

theorem location_label (b : Nat) (j : Fin 21) (u : Fin (cellSize b j)) :
    label (location b j u)=j := by
  apply Fin.ext
  change (21*u.val+j.val)%21=j.val
  have jhi := j.isLt
  omega

theorem label_location (b : Nat) (j : Fin 21) (x : Fin b) (same : label x=j) :
    ∃ u, location b j u=x := by
  have e := congrArg Fin.val same
  change x.val%21=j.val at e
  have xb := x.isLt
  have jhi := j.isLt
  let u : Fin (cellSize b j) := ⟨x.val/21,by unfold cellSize; omega⟩
  exact ⟨u,Fin.ext (by change 21*(x.val/21)+j.val=x.val; omega)⟩

def pool (b : Nat) (large : 462≤b) (W : Fin 21→WeightBook b) (j : Fin 21) : Pool b :=
  ⟨cellSize b j,location b j,location_injective b j,cell_upper b j,cell_balanced b large j,W j⟩

def layout (b : Nat) (large : 462≤b) (mask : Fin b→Fin b→Bool) : PoolLayout b 21 :=
  ⟨label,fun j => PaperPressure.sampleDenom sigma (cellSize b j),
    fun j => PaperPressure.sample_denom_positive sigma (by decide +kernel) _ (cell_pos b large j),
    mask⟩

def localSet {b : Nat} (j : Fin 21) (Y : List (Fin b)) : List (Fin (cellSize b j)) :=
  (List.finRange (cellSize b j)).filter (fun u => decide (location b j u∈Y))

theorem localSet_iff {b : Nat} (j : Fin 21) (Y : List (Fin b)) (u : Fin (cellSize b j)) :
    u∈localSet j Y↔location b j u∈Y := by
  simp [localSet]

theorem localSet_nodup {b : Nat} (j : Fin 21) (Y : List (Fin b)) :
    (localSet j Y).Nodup := (List.nodup_finRange _).filter _

theorem localSet_image {b : Nat} (j : Fin 21) (Y : List (Fin b)) (nd : Y.Nodup) :
    ((localSet j Y).map (location b j)).Perm (Y.filter (fun x => decide (label x=j))) := by
  apply (List.perm_ext_iff_of_nodup _ (nd.filter _)).mpr
  · intro x
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨u,seen,rfl⟩
      exact ⟨(localSet_iff j Y u).mp seen,location_label b j u⟩
    · rintro ⟨inside,place⟩
      obtain ⟨u,h⟩ := label_location b j x place
      exact ⟨u,(localSet_iff j Y u).mpr (h ▸ inside),h⟩
  · exact List.pairwise_map.mpr ((localSet_nodup j Y).imp (fun ne eq => ne (location_injective b j eq)))

theorem pool_exact {b : Nat} (large : 462≤b) (mask : Fin b→Fin b→Bool) (j : Fin 21) :
    (layout b large mask).poolSize j=cellSize b j := by
  have p := (localSet_image j (List.finRange b) (List.nodup_finRange _)).length_eq
  rw [List.length_map] at p
  have e : localSet j (List.finRange b)=List.finRange (cellSize b j) := by
    unfold localSet
    exact List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _))
  rw [e,List.length_finRange] at p
  exact p.symm

theorem real_local_size {b : Nat} (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (j : Fin 21) (Y : List (Fin b)) (nd : Y.Nodup) :
    (localSet j Y).length=((layout b large mask).inPool j Y).length := by
  have p := (localSet_image j Y nd).length_eq
  change (localSet j Y).length=(Y.filter (fun x => decide (label x=j))).length
  simpa only [List.length_map] using p

theorem real_hit_count {b : Nat} (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (i : Fin b) (j : Fin 21) (Y : List (Fin b)) (nd : Y.Nodup) :
    SampleFactorial.hitCountIn (layout b large mask) i j Y=
      rowMass (localSet j Y) (fun u => bit mask i (location b j u)) := by
  let W := fun u : Fin b => bit mask i u
  let L := Y.filter (fun x => decide (label x=j))
  have e := rowMass_perm (localSet_image j Y nd) W
  rw [rowMass_map] at e
  unfold SampleFactorial.hitCountIn
  have eq : Y.filter ((layout b large mask).allows i j)=L.filter (mask i) := by
    dsimp only [L]
    rw [List.filter_filter]
    apply congrArg (fun p => Y.filter p)
    funext x
    change (decide (label x=j) && mask i x)=(mask i x && decide (label x=j))
    exact Bool.and_comm _ _
  have ew : rowMass L W=((L.filter (mask i)).length:Rat) := by
    have a := rowMass_filter L (mask i) (fun _ => (1:Rat))
    rw [rowMass_const,Rat.one_mul] at a
    exact a.symm
  change rowMass (localSet j Y) (fun u => bit mask i (location b j u))=rowMass L W at e
  rw [eq,←ew,←e]

theorem physical_rectangle {b : Nat} (large : 462≤b) (W : Fin 21→WeightBook b)
    (mask : Fin b→Fin b→Bool) (j : Fin 21) (I Y : List (Fin b)) (id : I.Nodup) (yd : Y.Nodup)
    (ζ : Rat) (ζ0 : 0≤ζ) (d : Nat) (d0 : 0<d)
    (room : (44:Rat)≤ζ*ζ*(cellSize b j:Rat)) (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (live : (pool b large W j).Checked sigma (slack (cellSize b j) d) mask) :
    rowMass I (fun i => SampleFactorial.hitCountIn (layout b large mask) i j Y)≤
      sigma*(I.length:Rat)*(((layout b large mask).inPool j Y).length:Rat)+
        ζ*((layout b large mask).poolSize j:Rat)*((layout b large mask).poolSize j:Rat) := by
  let P := pool b large W j
  let X := localSet j Y
  let F : Fin b→Fin (cellSize b j)→Bool := fun i x => mask i (location b j x)
  let L := List.finRange (cellSize b j)
  let w : Fin (cellSize b j)→Rat := fun x => if x∈X then 1 else 0
  have whole := (Pool.Checked.local_basic live).rectangle sigma_unit ζ0 d0 P.balanced room eps I id w 1
    (fun x => by unfold w; split <;> decide) (by decide)
  have h := whole.2
  have same : weightedRectangle sigma F I w=discrepancy sigma F I X := by
    change rowMass L (fun x => w x*column sigma F I x)=rowMass X (column sigma F I)
    have perm : (L.filter (fun x => decide (x∈X))).Perm X :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (localSet_nodup _ _)).mpr
        (by intro x; simp [X])
    rw [←rowMass_perm perm,rowMass_filter]
    apply rowMass_congr
    intro x _
    by_cases hs : x∈X <;> simp [w,hs,Rat.one_mul,Rat.zero_mul]
  change weightedRectangle sigma F I w≤1*ζ*(cellSize b j:Rat)*(cellSize b j:Rat) at h
  rw [same,Rat.one_mul] at h
  have eq (x : Fin (cellSize b j)) :
      column sigma F I x=rowMass I (fun i => bit F i x)+(-sigma)*(I.length:Rat) := by
    unfold column centered
    have var (i : Fin b) : bit F i x-sigma=bit F i x+(-sigma) := Rat.sub_eq_add_neg _ _
    rw [rowMass_congr _ _ _ (fun i _ => var i),rowMass_add,rowMass_const]
  unfold discrepancy at h
  rw [rowMass_congr _ _ _ (fun x _ => eq x),rowMass_add,rowMass_swap,rowMass_const] at h
  rw [pool_exact,←real_local_size large mask j Y yd]
  have pay (i : Fin b) : rowMass X (fun x => bit F i x)=
      SampleFactorial.hitCountIn (layout b large mask) i j Y := (real_hit_count large mask i j Y yd).symm
  rw [rowMass_congr _ _ _ (fun i _ => pay i)] at h
  grind


/-- Put the exact physical palette, both sample denominators, every
local rectangle, and every global pair/intersection on one tape. -/
theorem exact_diffuse_mask_layout (b n Q d k : Nat) (large : 462≤b) (Q0 : 0<Q) (d0 : 0<d)
    (order : originalGrowingOrder (22*d) Q≤n) (cells : 2*(n/(2*Q))≤22*b)
    (rank : k≤8*(n.log2.log2+2)) (W : Fin 21→WeightBook b)
    (ζ : Rat) (ζ0 : 0≤ζ) (room : ∀ j : Fin 21,(44:Rat)≤ζ*ζ*(cellSize b j:Rat))
    (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ) :
    ∃ ω∈Coins.outcomes (tape b b),
      (∀ j,(pool b large W j).Checked sigma (slack (cellSize b j) d) (project ω)) ∧
      (∀ j,(b:Rat)≤23000*((layout b large (project ω)).minDenom j:Rat)) ∧
      (∀ j,(99:Rat)/100*sigma*((layout b large (project ω)).poolSize j:Rat)≤
        ((layout b large (project ω)).minDenom j:Rat)) ∧
      (∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→∀ j,
        rowMass I (fun i => SampleFactorial.hitCountIn (layout b large (project ω)) i j Y)≤
          sigma*(I.length:Rat)*(((layout b large (project ω)).inPool j Y).length:Rat)+
            ζ*((layout b large (project ω)).poolSize j:Rat)*((layout b large (project ω)).poolSize j:Rat)) ∧
      ∀ I : List (Fin b),I.length=k→I.Nodup→commonCount I (project ω)≤2*(b:Rat)*sigma^k := by
  obtain ⟨ω,live,checked,intersection⟩ := global_mask_growing (pool b large W) d Q n k d0 Q0 order cells rank
  refine ⟨ω,live,checked,?_,?_,?_,intersection⟩
  · intro j
    exact PaperPressure.sample_small_cut_floor sigma (by decide +kernel) b _
      (cell_balanced b large j)
  · intro j
    rw [pool_exact]
    exact PaperPressure.sample_denom_true sigma (by decide +kernel) _
  · intro I Y id yd j
    exact physical_rectangle large W (project ω) j I Y id yd ζ ζ0 d d0 (room j) eps (checked j)

end BHPT.SmallCore.MaskCoins.GlobalPools.CyclicCells
