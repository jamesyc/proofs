module
public import BHPT.SmallCoreDiffuseBlocks

@[expose] public section

/-! The first VL sample prefix is available in every native diffuse
block. The good-weight inventory excludes the actual owner seeds and
charges every original bad site against the original degree + child bill. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility SampleFactorial.Tickets SiteInventory

theorem Prepared.seed_count {F : Family b} {t ρ : Rat} (P : Prepared F t ρ) (i : Fin b) :
    (P.initial.live i).length≤2000 := by
  by_cases h : ∃ o,P.labels.name o=i
  · obtain ⟨o,rfl⟩ := h
    change ((P.labels.initial P.design P.supply).live (P.labels.name o)).length≤2000
    rw [P.labels.initial_live P.design P.supply,P.design.chosenSites_length P.supply o]
    have eq := P.labels.owned_exact P.design o
    have cap := P.labels.owned_capacity P.design (P.labels.name o)
    grind
  · have e : i∉P.labels.all := fun hi => h ((P.labels.all_iff i).mp hi)
    change ((P.labels.initial P.design P.supply).live i).length≤2000
    rw [P.labels.initial_other P.design P.supply i e]
    simp

theorem Prepared.unplaced_good {F : Family b} {t ρ : Rat} (P : Prepared F t ρ)
    (i : Fin b) (root : Fin (F i).order)
    (T C : Rat) (T0 : 0<T) (t0 : 0<t) (c100 : 100≤C)
    (ρ0 : 0≤ρ) (ρtiny : ρ≤(1:Rat)/400000)
    (size : 2≤(F i).size)
    (near : (99:Rat)/100*t≤((F i).size:Rat) ∧ ((F i).size:Rat)≤(101:Rat)/100*t)
    (few : ((F i).coreGraph.edges.length:Rat)≤T) (Tsmall : T≤t/4)
    (diffuse : ∀ u∈(F i).coreLabels,(tipCount (F i) u:Rat)≤2*ρ*t) :
    (28:Rat)/100*t≤rowMass ((order (F i) root (P.initial.live i)).filter
      (good (F i) root (P.initial.live i) (t/T) C)) (fun x => (tipCount (F i) x:Rat)) := by
  let G := F i
  let seed := P.initial.live i
  let W (x : Fin G.order) : Rat := (tipCount G x:Rat)
  let ord := order G root seed
  let flag := good G root seed (t/T) C
  have nd := order_distinct G root seed
  have exactList : (ord++seed).Perm G.coreLabels := by
    apply (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange _).filter _)).mpr
    · intro u
      rw [List.mem_append,order_iff]
      exact ⟨fun h => h.elim And.left (fun hu => (P.initial_core i u hu).1),
        fun h => if hs : u∈seed then .inr hs else .inl ⟨h,hs⟩⟩
    · exact List.nodup_append.mpr ⟨nd,P.initial.distinct i,fun a ha z hz eq =>
        ((order_iff G root seed a).mp ha).2 (eq ▸ hz)⟩
  have massEq := rowMass_perm exactList W
  change ((ord++seed).map W).sum=(G.coreLabels.map W).sum at massEq
  rw [List.map_append,List.sum_append] at massEq
  change rowMass ord W + rowMass seed W = rowMass G.coreLabels W at massEq
  have coreEq := congrArg (fun x : Nat => (x:Rat)) (tip_partition G size)
  push_cast at coreEq
  rw [←Weighted.Hybrid.TinyTape.rowMass_nat G.coreLabels (tipCount G)] at coreEq
  have seedEq := rowMass_le seed W (fun _ => 2*ρ*t)
    (fun u hu => diffuse u (P.initial_core i u hu).1)
  rw [rowMass_const] at seedEq
  have ns : (seed.length:Rat)≤2000 := Rat.natCast_le_natCast.mpr (P.seed_count i)
  have scalar := Rat.mul_le_mul_of_nonneg_left ns
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) ρ0) (Rat.le_of_lt t0))
  have ro := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt t0)
  have seedCap : rowMass seed W≤t/100 := by grind
  have div0 : 0≤t/T := Rat.mul_nonneg (Rat.le_of_lt t0) (Rat.le_of_lt (Rat.inv_pos.mpr T0))
  have fee := bad_weight_charge G root seed (t/T) C div0
  rw [←Weighted.Hybrid.TinyTape.rowMass_nat G.coreLabels (tipCount G)] at fee
  change C*rowMass (ord.filter (fun x => !flag x)) W≤
    (t/T)*(2*(G.coreGraph.edges.length:Rat))+rowMass G.coreLabels W at fee
  have bound := Rat.mul_le_mul_of_nonneg_left few div0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt T0)] at bound
  have pn := rowMass_le (ord.filter (fun x => !flag x)) (fun _ => 0) W (fun _ _ => Rat.natCast_nonneg)
  rw [rowMass_const,Rat.zero_mul] at pn
  have cn := Rat.mul_le_mul_of_nonneg_right c100 pn
  have partition := rowMass_partition ord flag W
  change (28:Rat)/100*t≤rowMass (ord.filter flag) W
  grind

/-- Supplies the literal sample prefix from the same native data as
the diffuse-block allocator. Bad sites are kept in their original
chronological positions but contribute no sample mass. -/
theorem Prepared.sample_prefix_of_class {F : Family b} (ρ : Rat) (n : Nat)
    (P : Prepared F (exactMean F) ρ) (n4 : 4≤n) (b0 : 0<b)
    (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/400000) (k : Int)
    (classify : ∀ i,sizeClass F ρ n i=k)
    (minGuest : ∀ i,(n:Rat)/2≤((F i).size:Rat))
    (coreSmall : ∀ i,((F i).coreCount:Rat)≤(n:Rat)/8)
    (diffuse : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤ρ*(n:Rat))
    (C α₀ : Rat) (C100 : 100≤C) (α0 : 0<α₀) (αmax : α₀≤(28:Rat)/100)
    (i : Fin b) (root : Fin (F i).order) :
    let t := exactMean F
    let fixed := P.initial.live i
    let flag := good (F i) root fixed (t/((n:Rat)/8)) C
    ∃ U V,order (F i) root fixed=U++V ∧
      α₀*t≤rowMass (U.filter flag) (fun x => (tipCount (F i) x:Rat)) ∧
      rowMass (U.filter flag) (fun x => (tipCount (F i) x:Rat))<(α₀+2*ρ)*t := by
  let t := exactMean F
  have n4r : (4:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr n4
  have npos : 0<(n:Rat) := by grind
  have tlo : (n:Rat)/2≤t := exactMean_ge F b0 _ minGuest
  have tp : 0<t := by grind
  have wins := size_near_exactMean F ρ n b0 (Rat.mul_pos ρ0 npos) k classify i
  have small := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt npos)
  have ge : 2≤(F i).size := by
    apply Rat.natCast_le_natCast.mp
    have hi := minGuest i
    change (2:Rat)≤_
    grind
  obtain ⟨r,hr⟩ := core_root (F i) ge
  have ccount := (F i).core_edge_count hr
  have ccap := Rat.natCast_le_natCast.mpr (show (F i).coreGraph.edges.length≤(F i).coreCount by omega)
  have wt (u) (um : u∈(F i).coreLabels) : (tipCount (F i) u:Rat)≤2*ρ*t := by
    have h := diffuse i u um
    have base : (n:Rat)≤2*t := by grind
    have d := Rat.mul_le_mul_of_nonneg_left base (Rat.le_of_lt ρ0)
    grind
  have stock := P.unplaced_good i root ((n:Rat)/8) C (by grind) tp C100 (Rat.le_of_lt ρ0) ρtiny ge
    (by grind) (Rat.le_trans ccap (coreSmall i)) (by grind) wt
  have αstock := Rat.mul_le_mul_of_nonneg_right αmax (Rat.le_of_lt tp)
  obtain ⟨U,V,eq,lo,hi,_⟩ := sample_prefix (F i) root (P.initial.live i) (t/((n:Rat)/8))
    C (α₀*t) (2*ρ*t) (Rat.mul_pos α0 tp)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt ρ0)) (Rat.le_of_lt tp))
    (Rat.le_trans αstock stock) (fun u um => wt u ((order_iff _ _ _ _).mp um).1)
  refine ⟨U,V,eq,lo,?_⟩
  rwa [Rat.add_mul] 

end BHPT.SmallCore.DiffuseOwner
