module
public import BHPT.SmallCoreAssistedLargeNativeRows
public import BHPT.SmallCoreAssistedSmallConcrete
public import BHPT.SmallCoreExceptionalActualMenu
public import BHPT.SmallCoreSelectedSourceCanonical

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- The large guarded phase begins just after the actual maximal peel.
The unused cut is selected by the true original auxiliary menu. Numeric
bounds count only local donor debits. -/
def large_concrete_rates {C : List (Fin (m+1+p))}
    (b earlyCount : Nat) (ndQ : Z.exceptionPassive.Nodup) (ndW : Z.restLabels.Nodup)
    (sep : ∀ x∈C,x∉Z.exceptionPassive)
    (outside : ∀ x∈Z.restLabels,x∉Z.exceptionPassive++C)
    (zone : ((Z.exceptionPassive++C)++Z.restLabels)⊆Z.outerLabels)
    (groups : 9*C.length≤p) (big : 2000000≤p)
    (qfit : p≤Z.restLabels.length)
    (nPos : 0<n) (tiny : 600000000000000000*b≤n)
    (bFit : b≤Z.restLabels.length/1000) (early : earlyCount≤Z.restLabels.length*(Z.restLabels.length/1000)) :
    Z.LargeRates Z.exceptionPassive C Z.restLabels b (10^50) where
  qN := ndQ
  wN := ndW
  qLen := by simp [exceptionPassive]
  sep := sep
  outsideW := outside
  palette := zone
  groups := groups
  big := big
  bigK := by decide +kernel
  pos := nPos
  startEdges := earlyCount
  startMass := 0
  startQW := 0
  startCW := 0
  donorThreshold := Z.restLabels.length/10
  donorPos := by omega
  donorCap := Z.restLabels.length/10
  panelCap := Z.restLabels.length/1000
  massRate := by
    have dp : C.length*p≤p*p := Nat.mul_le_mul_right _ (by omega)
    have a := Nat.mul_le_mul tiny dp
    simp only [Nat.mul_zero,Nat.zero_add]
    have id : 2000000000*(C.length*(100*b*(3000000*p))) =
        (600000000000000000*b)*(C.length*p) := by
      calc
        _ = (2000000000*100*3000000)*b*(C.length*p) := by ac_rfl
        _ = _ := rfl
    rwa [id]
  donorRate := by
    let h := Z.restLabels.length
    let t := h/1000
    let s := h/10
    have dd : C.length≤h := by change C.length≤Z.restLabels.length; omega
    have x := Nat.add_le_add early (Nat.mul_le_mul dd bFit)
    have le : 2*(earlyCount+C.length*b)≤4*h*t := by
      have z := Nat.mul_le_mul_left 2 x
      change 2*(earlyCount+C.length*b)≤2*(h*t+h*t) at z
      simpa only [←Nat.two_mul,←Nat.mul_assoc] using z
    have hs : h≤11*s := by change Z.restLabels.length≤11*(Z.restLabels.length/10); omega
    have ht : 44*t≤s := by change 44*(Z.restLabels.length/1000)≤Z.restLabels.length/10; omega
    have hi := Nat.mul_le_mul_right (4*t) hs
    have he : h*(4*t)=4*h*t := by ac_rfl
    have hf : (11*s)*(4*t)=s*(44*t) := by
      calc
        _ = s*((11*4)*t) := by ac_rfl
        _ = _ := rfl
    rw [he,hf] at hi
    exact Nat.le_trans le (Nat.le_trans hi (Nat.mul_le_mul_left s ht))
  panelRate := by
    have qp : p≤2000*(Z.restLabels.length/1000) := by omega
    have bN : (100*(10^10+1)*2000)*b≤n :=
      Nat.le_trans (Nat.mul_le_mul_right b (by decide)) tiny
    have e := Nat.mul_le_mul_left (100*b*(10^10+1)) qp
    have i : (100*b*(10^10+1))*p=100*b*((10^10+1)*p) := by ac_rfl
    have j : (100*b*(10^10+1))*(2000*(Z.restLabels.length/1000))=
         ((100*(10^10+1)*2000)*b)*(Z.restLabels.length/1000) := by ac_rfl
    rw [i,j] at e
    simpa only [Nat.mul_zero,Nat.zero_add] using Nat.le_trans e (Nat.mul_le_mul_right _ bN)
  Wroom := by
    have dom : max (Z.restLabels.length/10+b) (Z.restLabels.length/1000)=
      Z.restLabels.length/10+b := Nat.max_eq_left (by omega)
    rw [dom,Nat.max_eq_left (Nat.zero_le _)]
    omega

/-- A fully executed genuine original large guarded schedule, resulting
cut graph, and original occurrence correspondence. Other auxiliary
routes and K_Z are deliberately kept as separate stages. -/
structure LargePanelReceipt {U : List (Fin (m+1+p))}
    (menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30)) where
  rates : Z.LargeRates Z.exceptionPassive menu.assisted Z.restLabels (coreBudget n R) (10^50)
  roster : List (LargeGuest Z.exceptionalFamily p (10^50) n (coreBudget n R)
    (U.length+Z.exceptionPassive.length) U.length)
  ids : roster.map LargeGuest.id=menu.assisted
  first : Z.LargeStock rates [] roster
  last : Z.LargeStock (A:=Z.exceptionalFamily) (q:=U.length+Z.exceptionPassive.length)
    (z:=U.length) rates menu.assisted []
  executed : LargeStock.Run Z rates first last
  H : Graph (m+1+p)
  rows : PassiveRows H p
  available : H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++last.prev)).edges
  ends : ∀ e∈H.edges,e.low∈Z.exceptionAndPassive ∧ e.high∈Z.exceptionAndPassive
  residue : H=last.cut.physical.residual
  initialArcs : first.cut.arcs=[]
  initialBooked : first.booked=[]

def LargePanelReceipt.OriginalSources {U : List (Fin (m+1+p))}
    {menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30)} (A : Z.LargePanelReceipt menu) : Prop :=
  ∀ j∈A.roster,∃ h : j.id∈U,j.eligible=menu.original j.id h

structure LargeAssistLeafPlan (U : List (Fin (m+1+p))) where
  threshold : Nat
  bump : Nat
  maxSize : Nat
  positive : 0<threshold
  budget : U.length*maxSize≤threshold*(Z.restLabels.length/100)
  sizes : ∀ x∈U,(Z.exceptionalFamily x).size≤maxSize
  cap : U.length+Z.exceptionPassive.length≤bump
  regime : p≤8*U.length

theorem native_large_assisted_scaled_booked {U : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30))
    (leafPlan : Option (Z.LargeAssistLeafPlan U))
    (some : menu.assisted≠[]) (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ P : Z.LargePanelReceipt menu,
      P.rates.donorThreshold=Z.restLabels.length/10 ∧ P.OriginalSources Z ∧
      P.last.prev.Perm (E++(P.executed.placedCore++P.last.cut.physical.paid)) ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
      ¬(onPanel ((Z.exceptionPassive++menu.assisted)++Z.restLabels) e ∧
        (e.low∈Z.restLabels ∨ e.high∈Z.restLabels)) →
      e∉(cutZone Z.exceptionPassive menu.assisted).edges →
      e∈(debitForest Z.hostGraph (Z.internalDebits++P.last.prev)).edges) ∧
      (∀ L,leafPlan=.some L →
        (∀ x,forestLoad P.executed.tipBill x≤L.threshold+L.bump) ∧
        mass P.executed.tipBill Prod.snd≤menu.assisted.length*L.maxSize ∧
        (∀ y∈Z.restLabels,(targetsInto P.last.core menu.assisted y).length≤U.length/10000000000+1) ∧
        LargeStock.AssistedDebt P.executed.donorBook U.length p menu.assisted.length ∧
        DegreeForecast P.executed.degreeBook Z.restLabels.length (coreBudget n R) menu.assisted.length) := by
  let C := menu.assisted
  let W := Z.restLabels
  let Q := Z.exceptionPassive
  let b := coreBudget n R
  have lenQ : Q.length=p := by simp [Q,exceptionPassive]
  have orig := Z.exception_separate
  have subs : U++Q⊆Z.exceptionActive++Q := fun _ h => (List.mem_append.mp h).elim
    (fun a => List.mem_append_left _ (peel.remain a)) (List.mem_append_right _)
  have origND : (U++Q).Nodup :=
    (List.nodup_append.mp orig).1.sublist (peel.remain_sublist_native.append_right Q)
  have un := (List.nodup_append.mp origND).1
  have qn := (List.nodup_append.mp origND).2.1
  have wn := (List.nodup_append.mp orig).2.1
  have cn := menu.assisted_nodup un
  have su : C⊆U := menu.assisted_inside
  have uc : ∀ x∈C,x∉Q := fun x hx h =>
    (List.nodup_append.mp origND).2.2 _ (su hx) _ h rfl
  have panel : (Q++C)⊆Z.exceptionalLabels := fun _ h =>
    (List.mem_append.mp h).elim (List.mem_append_right _) (fun a => List.mem_append_left _ (peel.remain (su a)))
  have both : (Q++C).Nodup := List.nodup_append.mpr ⟨qn,cn,fun x hx _ hy eq => uc x (eq.symm ▸ hy) hx⟩
  have apart : ∀ x∈W,x∉Q++C := fun x hx h =>
    (List.nodup_append.mp orig).2.2 _ (panel h) _ hx rfl
  have palette : ((Q++C)++W)⊆Z.outerLabels := fun _ h =>
    (List.mem_append.mp h).elim (fun a => List.mem_append_left _ (panel a)) (List.mem_append_right _)
  have ratio : 9*C.length≤p := menu.assisted_ratio sc.npos (by decide +kernel)
  obtain ⟨x,xc⟩ := List.exists_mem_of_ne_nil _ some
  obtain ⟨P,hP⟩ := menu.assisted_source x xc
  have Pnon : P.roster≠[] := by
    intro e
    have wt := P.weight
    rw [e] at wt
    have pos := sc.npos
    simp [mass] at wt
    omega
  obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil _ Pnon
  have pk : 10^50<p := Nat.lt_of_le_of_lt (P.bounds u um).1 (hP u um)
  have bigp : 2000000≤p := Nat.le_trans (by decide +kernel : 2000000≤10^50) (Nat.le_of_lt pk)
  obtain ⟨b0,tinyB,tinyK,smallmass,fit,tinyW,bFit⟩ :=
    Z.small_concrete_rates peel.remain un sc thin passiveSmall
  have fitP : p≤W.length := by
    change (Q++U).length≤W.length at fit
    rw [List.length_append,lenQ] at fit
    omega
  have stock : 10*(3000001*p+10000*U.length)≤n := by
    have θ := BlockClass.theta_inverse R
    have upperBound : (p:Rat)+(U.length:Rat)≤2*(BlockClass.theta R*(n:Rat)) := by
      have subU := un.length_le_of_subset peel.remain
      have cnt : (U.length:Rat)≤(Z.roster.debris.length:Rat) := Rat.natCast_le_natCast.mpr
        (by simpa [exceptionActive] using subU)
      have a := Z.roster.small
      rw [Rat.natCast_add] at a
      have z : 0≤(width n R:Rat) := Rat.natCast_nonneg
      grind
    have p2 : 100000000≤R^2 :=
      Nat.le_trans (by decide) (Nat.pow_le_pow_left sc.big 2)
    have p2pos : 0<((R^2:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos sc.Rpos)
    have toRat : (100000000:Rat)≤((R^2:Nat):Rat) := Rat.natCast_le_natCast.mpr p2
    have inv := Rat.mul_le_mul_of_nonneg_right toRat (Rat.le_of_lt (Rat.inv_pos.mpr p2pos))
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p2pos),←θ] at inv
    have massR := Rat.mul_le_mul_of_nonneg_left upperBound (by decide : (0:Rat)≤50000000)
    have high := Rat.mul_le_mul_of_nonneg_right inv (Rat.natCast_nonneg (a:=n))
    have product : (50000000:Rat)*(2*(BlockClass.theta R*(n:Rat))) =
        100000000*BlockClass.theta R*(n:Rat) := by
      rw [←Rat.mul_assoc,←Rat.mul_assoc,show (50000000:Rat)*2=100000000 by decide +kernel]
    rw [product] at massR
    have asNat : 50000000*(p+U.length)≤n := Rat.natCast_le_natCast.mp (by
      rw [Rat.natCast_mul,Rat.natCast_add]
      change _≤(n:Rat)
      exact Rat.le_trans massR (by simpa only [Rat.one_mul] using high))
    omega
  obtain ⟨jobs,ids,gn,gi,names⟩ := compile_large_roster_original Q C p b (10^50) n _ U.length
    lenQ qn (by omega) (by omega) (by decide +kernel) stock
    (fun x h => menu.original x (menu.assisted_inside h)) menu.assisted_source_original
  have actual (j) (h : j∈jobs) : ∃ hx : j.id∈U,j.eligible=menu.original j.id hx := by
    obtain ⟨hj,eq⟩ := names j h
    exact ⟨menu.assisted_inside hj,eq⟩
  obtain ⟨init,ignored,bill,nd,on,ignoredOff,il,deg⟩ := Z.peeled_projected_stock peel prior edges tinyW
  have outOff : ∀ e∈ignored,¬onPanel ((Q++C)++W) e := by
    intro e em h
    have map (v : Fin (m+1+p)) (vm : v∈(Q++C)++W) : v∈(Q++U)++W :=
      (List.mem_append.mp vm).elim
        (fun first => List.mem_append_left _ ((List.mem_append.mp first).elim
          (List.mem_append_left _) (fun a => List.mem_append_right _ (su a))))
        (List.mem_append_right _)
    exact ignoredOff e em ⟨map _ h.1,map _ h.2⟩
  obtain ⟨_,mass0,pW,Wp⟩ := init_early_from_W
    (fun y yw yq => apart y yw (List.mem_append_left _ yq)) on
  let rates := Z.large_concrete_rates b init.length qn wn uc apart palette ratio bigp fitP
    sc.npos tinyB bFit il
  let first := LargeStock.start_outside Z rates jobs ids cn prior bill outOff
    (fun e eh inCut => apart e.low (on e eh).1
      (clique_iff_onPanel.mp (mem_debitForest.mp inCut).1).1)
    gn gi (Nat.le_refl _) (by rw [mass0]; exact Nat.zero_le _)
    (fun x h => by rw [pW x h]; exact Nat.zero_le _)
    (fun x h => by
      have sep : x∉W := fun wx => apart x wx (List.mem_append_right _ h)
      have absent : targetsInto init W x=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hm
        obtain ⟨e,em,eq⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
        have t := List.mem_filter.mp em
        have atX : x=e.low ∨ x=e.high := of_decide_eq_true t.2
        have loc := on e t.1
        exact sep (atX.elim (fun a => a.symm ▸ loc.1) (fun a => a.symm ▸ loc.2))
      rw [absent]
      exact Nat.zero_le _)
    (fun x _ => Nat.le_trans (deg x) (by
      change width n R≤W.length/10+b
      change width n R≤W.length/1000 at tinyW
      omega))
    (fun x h => by rw [Wp x h]; exact Nat.zero_le _)
  have profile := Z.exceptional_profile sc ok peel.remain
  have ns (j : LargeGuest Z.exceptionalFamily p (10^50) n b (U.length+Q.length) U.length)
      (hj : j∈jobs) : j.id∈U := su (ids ▸ List.mem_map.mpr ⟨j,hj,rfl⟩)
  have make :
      ∃ last : Z.LargeStock rates C ([] : List (LargeGuest Z.exceptionalFamily p (10^50) n b
          (U.length+Q.length) U.length)),∃ trace : LargeStock.Run Z rates first last,
        last.ignored=first.ignored ∧
        (∀ e∈last.core,e∈first.core ∨ (onPanel ((Q++C)++W) e ∧ (e.low∈W ∨ e.high∈W))) ∧
        (∀ L,leafPlan=.some L →
          (∀ x,forestLoad trace.tipBill x≤L.threshold+L.bump) ∧
          mass trace.tipBill Prod.snd≤C.length*L.maxSize ∧
          (∀ y∈W,(targetsInto last.core C y).length≤U.length/10000000000+1) ∧
          LargeStock.AssistedDebt trace.donorBook U.length p C.length ∧
          DegreeForecast trace.degreeBook W.length b C.length) := by
    cases leafPlan with
    | none =>
      obtain ⟨last,⟨trace⟩,skip,placed⟩ := LargeStock.run_all_scoped Z rates first
        (fun j hj => (profile _ (ns j hj)).2.2.1) (fun j hj => (profile _ (ns j hj)).2.2.2)
      exact ⟨last,trace,skip,placed,fun _ h => by cases h⟩
    | some L =>
      have dc := cn.length_le_of_subset su
      have jk : jobs.length=C.length := List.length_map _ ▸ congrArg List.length ids
      have budget : mass ([] : List (Fin (m+1+p)×Nat)) Prod.snd+jobs.length*L.maxSize≤L.threshold*(W.length/100) := by
        simp only [mass,List.map_nil,List.sum_nil,Nat.zero_add,jk]
        exact Nat.le_trans (Nat.mul_le_mul_right _ dc) L.budget
      have UL : U.length≤W.length := by
        change (Q++U).length≤W.length at fit
        rw [List.length_append] at fit
        omega
      have room : 1+p/1000+rates.donorCap+b+3+max (rates.donorThreshold+b) rates.panelCap+
          3*(max rates.panelCap rates.startCW)+W.length/100+(W.length/100+U.length/5+W.length/20)≤W.length := by
        change 1+p/1000+W.length/10+b+3+max (W.length/10+b) (W.length/1000)+
          3*(max (W.length/1000) 0)+W.length/100+(W.length/100+U.length/5+W.length/20)≤W.length
        rw [Nat.max_eq_left (by omega : W.length/1000≤W.length/10+b),
          Nat.max_eq_left (Nat.zero_le _)]
        change b≤W.length/1000 at bFit
        omega
      have UB : 10^12≤U.length := by
        have big := Nat.lt_of_lt_of_le pk L.regime
        have t : (10:Nat)^12*8≤10^50 := by decide +kernel
        omega
      have BT : 10^20*b≤n := by
        have u : (10:Nat)^20≤100*10^50 := by decide +kernel
        exact Nat.le_trans (Nat.mul_le_mul_right b u) (by rw [Nat.mul_assoc];exact tinyK)
      have qfit : U.length+Q.length≤9*U.length := by
        rw [lenQ]
        have h := L.regime
        omega
      let outer : LargeStock.OutsideRates U.length n b p (10^50) (U.length+Q.length) C W :=
        ⟨dc,UB,UL,BT,L.regime,by decide +kernel,qfit,
          (Nat.le_div_iff_mul_le (by decide : 0<1000)).mp bFit |> (fun h => by rwa [Nat.mul_comm] at h)⟩
      have clear : n*mass first.core (qCost C)≤100*b*p*0 ∧
          ∀ y∈W,(targetsInto first.core C y).length≤U.length/10000000000+1 := by
        obtain ⟨_,zero,_,noContacts⟩ := init_early_from_W
          (fun y yw yc => apart y yw (List.mem_append_right _ yc)) on
        refine ⟨by change n*mass init (qCost C)≤_;rw [zero,Nat.mul_zero];exact Nat.zero_le _,?_⟩
        intro y yw
        change (targetsInto init C y).length≤_
        rw [noContacts y yw,List.length_nil]
        exact Nat.zero_le _
      obtain ⟨last,trace,skip,placed,load,used,endOut,debt,degree⟩ := LargeStock.run_all_tip_outer_scoped Z rates first []
        (Option.some outer) ⟨[],[],[]⟩ [] (fun _ _ => DegreeForecast.empty _ _)
        (fun _ _ => LargeStock.AssistedDebt.empty _ _)
        (fun _ _ => clear) L.threshold L.bump L.maxSize (W.length/100) L.positive budget
        (fun _ => Nat.zero_le _) (by simpa only [Option.isSome_some,ite_true] using room)
        (fun j hj => (profile _ (ns j hj)).2.2.1) (fun j hj => (profile _ (ns j hj)).2.2.2)
        (fun j hj => (profile _ (ns j hj)).1) (fun j hj => L.sizes _ (ns j hj))
        (fun j hj u => Nat.le_trans (Nat.le_of_lt (peel.closed _ (ns j hj) u)) L.cap)
      refine ⟨last,trace,skip,placed,?_⟩
      intro B same
      cases same
      refine ⟨by simpa only [List.append_nil] using load,
        by simpa only [List.append_nil,mass,List.map_nil,List.sum_nil,Nat.zero_add,jk] using used,(endOut outer rfl).2,?_,?_⟩
      · cases h : trace.donorBook
        simpa [h,DonorMeters.append] using debt outer rfl
      · simpa only [List.append_nil] using degree outer rfl
  obtain ⟨last,trace,skip,placed,limits⟩ := make
  obtain ⟨H,⟨rows⟩,avail,ends,res⟩ := LargeStock.native_rows Z rates last both panel
  refine ⟨⟨rates,jobs,ids,first,last,trace,H,rows,avail,ends,res,rfl,rfl⟩,rfl,actual,?_,?_,limits⟩
  · have done := last.named
    rw [skip,trace.core_split] at done
    change (Z.internalDebits++last.prev).Perm (ignored++((init++trace.placedCore)++last.cut.physical.paid)) at done
    have lhs := bill.append_right (trace.placedCore++last.cut.physical.paid)
    have h := done.trans (by simpa only [List.append_assoc] using lhs.symm)
    exact (List.perm_append_left_iff Z.internalDebits).mp h
  · intro e h outOfScope outsideCut
    exact LargeStock.foreign_fresh Z rates first last skip placed h outOfScope outsideCut

theorem native_large_assisted_scaled_carry {U : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30))
    (some : menu.assisted≠[]) (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ P : Z.LargePanelReceipt menu,
      P.rates.donorThreshold=Z.restLabels.length/10 ∧ E⊆P.last.prev ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
      ¬(onPanel ((Z.exceptionPassive++menu.assisted)++Z.restLabels) e ∧
        (e.low∈Z.restLabels ∨ e.high∈Z.restLabels)) →
      e∉(cutZone Z.exceptionPassive menu.assisted).edges →
      e∈(debitForest Z.hostGraph (Z.internalDebits++P.last.prev)).edges) := by
  obtain ⟨P,q,_,paid,accept,_⟩ := Z.native_large_assisted_scaled_booked peel prior edges menu none some sc ok thin passiveSmall
  exact ⟨P,q,fun e em => paid.mem_iff.mpr (List.mem_append_left _ em),accept⟩

theorem native_large_assisted_scaled_dated {U : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30))
    (some : menu.assisted≠[]) (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ P : Z.LargePanelReceipt menu,
      P.rates.donorThreshold=Z.restLabels.length/10 ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
      ¬(onPanel ((Z.exceptionPassive++menu.assisted)++Z.restLabels) e ∧
        (e.low∈Z.restLabels ∨ e.high∈Z.restLabels)) →
      e∉(cutZone Z.exceptionPassive menu.assisted).edges →
      e∈(debitForest Z.hostGraph (Z.internalDebits++P.last.prev)).edges) := by
  obtain ⟨P,q,_,_,accept,_⟩ := Z.native_large_assisted_scaled_booked peel prior edges menu none some sc ok thin passiveSmall
  exact ⟨P,q,accept⟩

theorem native_large_assisted_scaled_scoped {U : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30))
    (some : menu.assisted≠[]) (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ P : Z.LargePanelReceipt menu,
      ∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
      ¬(onPanel ((Z.exceptionPassive++menu.assisted)++Z.restLabels) e ∧
        (e.low∈Z.restLabels ∨ e.high∈Z.restLabels)) →
      e∉(cutZone Z.exceptionPassive menu.assisted).edges →
      e∈(debitForest Z.hostGraph (Z.internalDebits++P.last.prev)).edges := by
  obtain ⟨P,_,h⟩ := Z.native_large_assisted_scaled_dated peel prior edges menu some sc ok thin passiveSmall
  exact ⟨P,h⟩

theorem native_large_assisted_scaled {U : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (menu : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
      (U.length+Z.exceptionPassive.length) p (10^30))
    (some : menu.assisted≠[]) (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    Nonempty (Z.LargePanelReceipt menu) := by
  obtain ⟨P,_⟩ := Z.native_large_assisted_scaled_scoped peel prior edges menu some sc ok thin passiveSmall
  exact ⟨P⟩

end BHPT.SmallCore.Regular.Layout
