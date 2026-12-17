module
public import BHPT.SmallCoreHeavyRawSource

@[expose] public section

/-! Exact pre-seed sums on actual physical hosts and enough eligible
good unplaced mass to take the paper's measured prefix. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility DiffuseOwner SiteInventory
open DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {n Q T R r : Nat} {δ : Rat}
namespace ClassData
variable (D : ClassData F n R r) (P : BlockParameters b n Q T R δ)

theorem seed_guest_tips (size : 2^r≤b) (i : Fin b) :
    rowMass ((D.initial size).live i) (fun u => (tipCount (F i) u:Rat))=
      Raw.guestMass F (BlockClass.theta R) n r D.count i := by
  change rowMass ((List.finRange r).map (fun j : Fin r => D.heavyRoster.site i j)) _=_
  rw [rowMass_map]
  rfl

theorem seed_host_tips (size : 2^r≤b) (x : Fin b) :
    (mass (DiffuseOwner.current (D.initial size)) (DiffuseOwner.atHost (D.initial size) x):Rat)=
      Raw.hostMass F (BlockClass.theta R) n r D.count size x := by
  rw [←rowMass_nat,DiffuseOwner.current,SampleFactorial.rowMass_flatMap]
  let S := D.initial size
  let pay (i : Fin b) (j : Fin r) :=
    (DiffuseOwner.atHost S x (⟨i,D.heavyRoster.site i j⟩ : Site F):Rat)
  have rows (i : Fin b) : rowMass ((S.live i).map (fun u => (⟨i,u⟩ : Site F)))
      (fun e => (DiffuseOwner.atHost S x e:Rat))=rowMass (List.finRange r) (pay i) := by
    change rowMass (((List.finRange r).map (fun j : Fin r => D.heavyRoster.site i j)).map
      (fun u => (⟨i,u⟩ : Site F))) _ = _
    rw [rowMass_map,rowMass_map]
  rw [rowMass_congr _ _ _ (fun i _ => rows i),MaskGram.rowMass_swap]
  apply rowMass_congr
  intro j _
  let u := owner size x j
  let w := (Raw.weight F (BlockClass.theta R) n r D.count u j:Rat)
  have pay_eq (i : Fin b) : pay i j=if u=i then w else 0 := by
    have addr : (S.placement i).image (D.heavyRoster.site i j)=translated size i j :=
      D.heavyRoster.actualImage_site size i j
    by_cases ie : u=i
    · subst i
      change (DiffuseOwner.atHost S x (⟨u,D.heavyRoster.site u j⟩ : Site F):Rat)= if u=u then w else 0
      have hit : (S.placement u).image (D.heavyRoster.site u j)=x := addr.trans (owner_maps size x j)
      simp [DiffuseOwner.atHost,hit,w,Raw.weight]
    · have away : (S.placement i).image (D.heavyRoster.site i j)≠x := by
        rw [addr]
        exact fun atX => ie ((translate_owner_inj size j (atX.trans (owner_maps size x j).symm)).symm)
      change (DiffuseOwner.atHost S x (⟨i,D.heavyRoster.site i j⟩ : Site F):Rat)= if u=i then w else 0
      simp [DiffuseOwner.atHost,away,ie]
  rw [rowMass_congr _ _ _ (fun i _ => pay_eq i),rowMass_point _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange _)]

theorem seed_guest_spread (size : 2^r≤b) (R0 : 0<R) (n0 : 0<n) (n4 : 4≤n) (i j : Fin b) :
    let w (k : Fin b) := rowMass ((D.initial size).live k) (fun u => (tipCount (F k) u:Rat))
    w i≤w j+4*BlockClass.theta R*(n:Rat) ∧ w j≤w i+4*BlockClass.theta R*(n:Rat) := by
  dsimp only []
  rw [D.seed_guest_tips size i,D.seed_guest_tips size j]
  have q := Raw.guest_mass_stable F (BlockClass.theta R) n r D.count (BlockClass.theta_pos R0)
    n0 j i (D.enough n4 j) (D.maximum j) (D.sameRank i j)
  have d := Rat.le_of_lt (BlockClass.theta_pos R0)
  have i := Rat.natCast_nonneg (a:=n)
  constructor <;> grind

theorem seed_host_spread (size : 2^r≤b) (R0 : 0<R) (n0 : 0<n) (n4 : 4≤n)
    (reference x y : Fin b) :
    let w (k : Fin b) := (mass (DiffuseOwner.current (D.initial size)) (DiffuseOwner.atHost (D.initial size) k):Rat)
    w x≤w y+4*BlockClass.theta R*(n:Rat) ∧ w y≤w x+4*BlockClass.theta R*(n:Rat) := by
  dsimp only []
  rw [D.seed_host_tips size x,D.seed_host_tips size y]
  have q := fun z => Raw.host_mass_stable F (BlockClass.theta R) n r D.count size
    (BlockClass.theta_pos R0) n0 reference z (D.enough n4 reference) (D.maximum reference)
    (fun i => D.sameRank i reference)
  have a := q x
  have b := q y
  constructor <;> grind

/-- The nonseed good and bad rows partition the original nonseed
tips; the only uncounted edges are real original core edges. -/
theorem initial_guest_balance (size : 2^r≤b) (cores : ∀ i,(F i).coreCount≤T) (i : Fin b) :
    let A := D.toSource P size cores
    let f := fun u => (tipCount (F i) u:Rat)
    Raw.guestMass F (BlockClass.theta R) n r D.count i +
      (rowMass ((A.unplaced i).filter (A.ok i)) f+
        rowMass ((A.unplaced i).filter (fun u => !A.ok i u)) f) +
      ((F i).coreGraph.edges.length:Rat) = ((F i).size:Rat) := by
  intro A f
  let L := (A.seed.live i)++(A.unplaced i)
  have sep (u : Fin (F i).order) (ul : u∈A.seed.live i) :
      u∉A.unplaced i := fun m => (A.off i u m).2 ul
  have nd : L.Nodup := List.nodup_append.mpr
    ⟨A.seed.distinct i,order_distinct _ _ _,fun u ul v vm eq => sep u ul (eq.symm ▸ vm)⟩
  have perm : L.Perm (F i).coreLabels := by
    apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr
    intro u
    rw [show L=A.seed.live i++A.unplaced i from rfl,List.mem_append]
    constructor
    · rintro (s | m)
      · exact A.fixed i u s
      · exact (A.off i u m).1
    · intro uc
      by_cases m : u∈A.seed.live i
      · exact .inl m
      · exact .inr ((order_iff _ _ _ _).mpr ⟨uc,m⟩)
  have tip := congrArg (fun a : Nat => (a:Rat)) (tip_partition (F i) (A.size i))
  rw [Rat.natCast_add,←rowMass_nat,←rowMass_perm perm] at tip
  change rowMass L f+((F i).coreGraph.edges.length:Rat)=_ at tip
  have split : rowMass L f=rowMass (A.seed.live i) f+rowMass (A.unplaced i) f := by
    simp only [L,rowMass,List.map_append,List.sum_append]
  have cut := rowMass_partition (A.unplaced i) (A.ok i) f
  rw [split,cut] at tip
  have seed := D.seed_guest_tips size i
  rwa [show rowMass (A.seed.live i) f=_ from seed] at tip

/-- The paper's <.70 reference branch has ample good original stock.
In particular the later sample exists without an assumed supply. -/
theorem sample_good_mass (size : 2^r≤b) (cores : ∀ i,(F i).coreCount≤T) (reference : Fin b)
    (sample : Raw.guestMass F (BlockClass.theta R) n r D.count reference <
      (70:Rat)/100*exactMean F) :
      let A := D.toSource P size cores
      ∀ i,(20:Rat)/100*exactMean F≤
        rowMass ((A.unplaced i).filter (A.ok i)) (fun u => (tipCount (F i) u:Rat)) := by
  intro A i
  have n4 := P.bounds.2.2.2.2
  have n0 : 0<n := by omega
  have R0 := A.r0
  have near := (D.near_mean P A.b0 n0 i).1
  have mean := D.mean_lower A.b0
  have pos := Rat.le_of_lt A.t0
  have d := Rat.le_of_lt A.p0
  have pz := Rat.natCast_nonneg (a:=n)
  have cost := Rat.mul_le_mul_of_nonneg_left mean d
  have heal := Rat.mul_le_mul_of_nonneg_right (theta_le_rho P) pz
  have tiny := Rat.mul_le_mul_of_nonneg_right (rho_le P ((1:Rat)/10000) (by decide +kernel)) pos
  have stock := Raw.guest_mass_stable F (BlockClass.theta R) n r D.count (BlockClass.theta_pos R0)
    n0 reference i (A.size reference) (D.maximum reference) (D.sameRank i reference)
  have old := D.initial_guest_balance P size cores i
  have edge : ((F i).coreGraph.edges.length:Rat)≤precision R*(n:Rat) :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_trans (A.edges i) P.bounds.1)) P.short
  have bad := A.bad_bound i
  have pow : (400:Rat)≤(R:Rat)^4 := by
    rw [←Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (Nat.le_trans (by decide : 400≤1000000^4)
      (Nat.pow_le_pow_left P.big _))
  have bad_cost : rowMass ((A.unplaced i).filter (fun u => !A.ok i u))
      (fun u => (tipCount (F i) u:Rat))≤exactMean F/100 := by
    have z : 0<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr R0)
    apply Rat.le_trans bad
    apply div_le_from_mul z
    have low := Rat.mul_le_mul_of_nonneg_left pow
      (Rat.mul_nonneg pos (by decide +kernel : (0:Rat)≤(100:Rat)⁻¹))
    change (exactMean F/100)*400≤_ at low
    grind
  change Raw.guestMass F (BlockClass.theta R) n r D.count i+
    (rowMass ((A.unplaced i).filter (A.ok i)) (fun u => (tipCount (F i) u:Rat))+
      rowMass ((A.unplaced i).filter (fun u => !A.ok i u)) (fun u => (tipCount (F i) u:Rat)))+
        ((F i).coreGraph.edges.length:Rat)=((F i).size:Rat) at old
  have massfit := stock.1
  grind

end ClassData
end BHPT.SmallCore.Heavy
