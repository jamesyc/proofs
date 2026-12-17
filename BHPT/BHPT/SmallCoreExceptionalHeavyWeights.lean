module
public import BHPT.SmallCoreExceptionalHeavyChoiceReady

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat}

/-- Each row of the immutable original auxiliary book, extended at
an actual selected prefix, gives precisely a weight at that address.
The pair book is not filled with surrogate equal-weight entries. -/
structure HeavyWeights (B : HeavyPairBook g (Fin w)) (m : Nat) where
  row : Fin g→List (Fin w×Nat)
  exact : ∀ i,(row i).map Prod.fst=B.atGuest i
  heavy : ∀ i r,r∈row i→largeSite m r.2=true

namespace HeavyWeights
variable {m : Nat} {B : HeavyPairBook g (Fin w)} (W : HeavyWeights B m)

def actual (i : Fin g) (x : Fin w) := forestLoad (W.row i) x

private theorem map_unique {α : Type} (L : List (Fin w×α)) (nd : (L.map Prod.fst).Nodup)
    {a b : Fin w×α} (am : a∈L) (bm : b∈L) (eq : a.1=b.1) : a=b := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil am)
  | cons d L ih =>
    have both := List.nodup_cons.mp nd
    rcases List.mem_cons.mp am with ha|ha <;> rcases List.mem_cons.mp bm with hb|hb
    · exact ha.trans hb.symm
    · exact False.elim (both.1 (List.mem_map.mpr ⟨b,hb,eq.symm.trans (congrArg Prod.fst ha)⟩))
    · exact False.elim (both.1 (List.mem_map.mpr ⟨a,ha,eq.trans (congrArg Prod.fst hb)⟩))
    · exact ih both.2 ha hb

theorem heavy_actual {i : Fin g} {x : Fin w} (hx : x∈B.atGuest i) :
    largeSite m (W.actual i x)=true := by
  rw [←W.exact i] at hx
  obtain ⟨r,ri,rx⟩ := List.mem_map.mp hx
  have nd' : (W.row i |>.map Prod.fst).Nodup := by rw [W.exact]; exact B.siteDistinct _
  have exactRow : ((W.row i).filter (fun r=>decide (r.1=x))).Perm [r] := by
    have ndRow : (W.row i).Nodup := (List.pairwise_map.mp nd').imp (fun h e=>h (congrArg Prod.fst e))
    apply (List.perm_ext_iff_of_nodup (ndRow.filter _) (by simp)).mpr
    intro a
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
    exact ⟨fun h=>map_unique (W.row i) nd' h.1 ri (h.2.trans rx.symm),
      fun h=>h.symm ▸ ⟨ri,rx⟩⟩
  have eq := DegreeLedger.sum_filter_as_weight (W.row i) (fun t=>decide (t.1=x)) Prod.snd
  rw [(exactRow.map Prod.snd).sum_nat] at eq
  have ef : r.2=W.actual i x := by
    simpa only [actual,forestLoad,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,decide_eq_true_eq] using eq
  rw [←ef]
  exact W.heavy i r ri

def put (i : Fin g) (x : Fin w) (r : Nat) (no : x∉B.atGuest i) (fresh : x∉B.pairBan i)
    (heavy : largeSite m r=true) : HeavyWeights (B.put i x no fresh) m where
  row := fun j=>if j=i then (x,r)::W.row j else W.row j
  exact := fun j=>by by_cases h : j=i <;> simp [HeavyPairBook.put,h,W.exact]
  heavy := fun j t h=>by
    by_cases same : j=i
    · simp only [same,ite_true,List.mem_cons] at h
      exact h.elim (fun e=>e.symm ▸ heavy) (W.heavy _ _)
    · simp only [same,ite_false] at h
      exact W.heavy _ _ h

theorem put_load (i : Fin g) (x : Fin w) (r : Nat) (no : x∉B.atGuest i) (fresh : x∉B.pairBan i)
    (heavy : largeSite m r=true) (y : Fin w) :
    Series (fun j=>(W.put i x r no fresh heavy).actual j y)=
      Series (fun j=>W.actual j y)+(if x=y then r else 0) := by
  let shift : Fin g→Nat := fun j=>if i=j then (if x=y then r else 0) else 0
  have eq : (fun j=>(W.put i x r no fresh heavy).actual j y)=
      (fun j=>W.actual j y+shift j) := by
    funext j
    by_cases k : j=i
    · subst j
      simp only [actual,put,ite_true,shift]
      change (if x=y then r else 0)+_=_+(if x=y then r else 0)
      exact Nat.add_comm ..
    · simp [actual,put,shift,k,Ne.symm k]
  rw [eq,series_add,series_point i]

theorem row_bill (i : Fin g) :
    mass (B.atGuest i) (W.actual i)=mass (W.row i) Prod.snd := by
  have key (r : Fin w×Nat) (rm : r∈W.row i) : W.actual i r.1=r.2 := by
    have nd : (W.row i |>.map Prod.fst).Nodup := by rw [W.exact]; exact B.siteDistinct i
    have nd' := (List.pairwise_map.mp nd).imp (fun h e=>h (congrArg Prod.fst e))
    have pp : ((W.row i).filter (fun e=>decide (e.1=r.1))).Perm [r] := by
      apply (List.perm_ext_iff_of_nodup (nd'.filter _) (by simp)).mpr
      intro a
      simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
      exact ⟨fun h=>map_unique (W.row i) nd h.1 rm h.2,fun h=>h.symm ▸ ⟨rm,rfl⟩⟩
    have eq := DegreeLedger.sum_filter_as_weight (W.row i) (fun t=>decide (t.1=r.1)) Prod.snd
    rw [(pp.map Prod.snd).sum_nat] at eq
    simpa only [actual,forestLoad,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,decide_eq_true_eq] using eq.symm
  rw [←W.exact i]
  unfold mass
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left key)

theorem zero_outside {i : Fin g} {x : Fin w} (h : x∉B.atGuest i) :
    W.actual i x=0 := by
  unfold actual forestLoad mass
  have z := W.exact i
  rw [List.map_congr_left (g:=fun _ => (0:Nat))]
  · simpa only [mass,Nat.zero_mul] using (mass_const (W.row i) 0)
  · intro r rr
    apply ite_eq_right
    intro e
    exact h (z ▸ List.mem_map.mpr ⟨r,rr,e⟩)

theorem column_bill (x : Fin w) :
    mass (guestAt B x) (fun i=>W.actual i x)=Series (fun i=>W.actual i x) := by
  unfold guestAt Series mass
  rw [DegreeLedger.sum_filter_as_weight]
  apply congrArg List.sum
  rw [List.finRange,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  
  by_cases r : x∈B.atGuest i
  · simp [r]
  · simp [r,W.zero_outside r]

end HeavyWeights

/-- The cumulative data never replaces installed auxiliary dates.
Only selected original sites contribute to the greedy load ledger. -/
structure WeightedHeavyPrefix (B : HeavyPairBook g (Fin w)) (m : Nat)
    (aux : Fin g→List (Fin w×Nat)) (S : Fin w→Nat) where
  weights : HeavyWeights B m
  paid : Fin g→List (Fin w×Nat)
  rowEq : ∀ i,weights.row i=paid i++aux i
  selectedEq : ∀ i,(paid i).map Prod.fst=B.selected i
  loadEq : ∀ y,S y=Series (fun i=>forestLoad (paid i) y)

namespace WeightedHeavyPrefix
variable {m : Nat} {B : HeavyPairBook g (Fin w)} {aux : Fin g→List (Fin w×Nat)} {S : Fin w→Nat}

def start (aux : Fin g→List (Fin w×Nat)) (nd : ∀ i,((aux i).map Prod.fst).Nodup)
    (heavy : ∀ i r,r∈aux i→largeSite m r.2=true) :
    WeightedHeavyPrefix (HeavyPairBook.start (fun i=>(aux i).map Prod.fst) nd) m aux (fun _=>0) where
  weights := ⟨aux,fun _=>rfl,heavy⟩
  paid := fun _=>[]
  rowEq := fun _=>rfl
  selectedEq := fun _=>rfl
  loadEq := by intro y; change 0=Series (fun _ : Fin g=>0); rw [series_const,Nat.mul_zero]

def put (P : WeightedHeavyPrefix B m aux S) (i : Fin g) (x : Fin w) (r : Nat)
    (no : x∉B.atGuest i) (fresh : x∉B.pairBan i) (heavy : largeSite m r=true) :
    WeightedHeavyPrefix (B.put i x no fresh) m aux (update S ⟨x,r,[]⟩) where
  weights := P.weights.put i x r no fresh heavy
  paid := fun j=>if j=i then (x,r)::P.paid j else P.paid j
  rowEq := by
    intro j
    by_cases e : j=i <;> simp [HeavyWeights.put,e,P.rowEq]
  selectedEq := by
    intro j
    by_cases e : j=i <;> simp [HeavyPairBook.put,e,P.selectedEq]
  loadEq := by
    intro y
    let add : Fin g→Nat := fun j=>if i=j then (if x=y then r else 0) else 0
    have eq :
        (fun j=>forestLoad (if j=i then (x,r)::P.paid j else P.paid j) y)=
          (fun j=>forestLoad (P.paid j) y+add j) := by
      funext j
      by_cases e : j=i
      · subst j
        simp only [add,ite_true]
        change (if x=y then r else 0)+_=_+(if x=y then r else 0)
        exact Nat.add_comm ..
      · simp [add,e,Ne.symm e]
    rw [eq,series_add,series_point i,←P.loadEq]
    by_cases e : x=y
    · simp [update,e]
    · simp [update,e,Ne.symm e]

theorem row_cap (P : WeightedHeavyPrefix B m aux S) (i : Fin g) (a s : Nat)
    (auxCap : mass (aux i) Prod.snd≤a*m) (paidCap : mass (P.paid i) Prod.snd≤s*m) :
    mass (B.atGuest i) (P.weights.actual i)≤(a+s)*m := by
  rw [P.weights.row_bill,P.rowEq,mass_append_exact,Nat.add_mul]
  simpa only [Nat.add_comm] using Nat.add_le_add paidCap auxCap

theorem col_cap (P : WeightedHeavyPrefix B m aux S) (x : Fin w) (a s : Nat)
    (auxCap : Series (fun i=>forestLoad (aux i) x)≤a*m) (paidCap : S x≤s*m) :
    mass (guestAt B x) (fun i=>P.weights.actual i x)≤(a+s)*m := by
  have loadEq : (fun i=>P.weights.actual i x)=(fun i=>forestLoad (aux i) x+forestLoad (P.paid i) x) := by
    funext i
    unfold HeavyWeights.actual forestLoad
    rw [P.rowEq,mass_append_exact,Nat.add_comm]
  rw [P.weights.column_bill,loadEq,series_add,←P.loadEq,Nat.add_mul]
  exact Nat.add_le_add auxCap paidCap

end WeightedHeavyPrefix

section Concrete
variable {T : Tree} {E : List (Edge w)} {fixed : List (Fin T.order)}
variable {Q W C : List (Fin w)} {m Bcap oc core : Nat}
variable {marker : Fin T.order→Bool} {root : Fin T.order}
variable {seed : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) fixed}
variable {done pending : List (CoreMove T.order)}
variable {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
variable {b : HeavyPairBook g (Fin w)} {aux : Fin g→List (Fin w×Nat)} {S : Fin w→Nat}

theorem concrete_heavy_step_books
    (chron : ChronologyPrefix (oc:=oc) (core:=core) (Q:=Q) (W:=W) marker root seed done pending P)
    (D : WeightedHeavyPrefix b m aux S) (i : Fin g)
    (sub : C⊆Q) (apart : ∀ y∈W,y∉Q)
    (r : Nat) (lo : r^100≤m) (hi : m<(r+1)^100) (cut : 10000*(Bcap+1)≤r)
    (m0 : 0<m)
    (rCap : ∀ j,mass (D.weights.row j) Prod.snd≤Bcap*m)
    (cCap : ∀ y,Series (fun j=>D.weights.actual j y)≤Bcap*m)
    (paidTrue : ((D.paid i).map Prod.fst).Perm ((sampled done).map P.image))
    (auxTrue : ((aux i).map Prod.fst).Perm ((fixed.map P.image).filter (fun x=>decide (x∈Q)))) :
    HeavyStepBooks i D.weights.actual done P b C m Bcap := by
  have all : (b.atGuest i).Perm (((sampled done).map P.image)++((fixed.map P.image).filter (fun x=>decide (x∈Q)))) := by
    rw [←D.weights.exact,D.rowEq,List.map_append]
    exact paidTrue.append auxTrue
  have attach : b.atGuest i⊆(done.map Prod.fst++fixed).map P.image := by
    intro y ym
    rcases List.mem_append.mp (all.mem_iff.mp ym) with hs|hf
    · obtain ⟨u,um,e⟩ := List.mem_map.mp hs
      exact List.mem_map.mpr ⟨u,List.mem_append_left _ ((roster_split done u).mpr (.inl um)),e⟩
    · obtain ⟨u,um,e⟩ := List.mem_map.mp (List.mem_filter.mp hf).1
      exact List.mem_map.mpr ⟨u,List.mem_append_right _ um,e⟩
  have rc j : mass (b.atGuest j) (D.weights.actual j)≤Bcap*m :=
    (D.weights.row_bill j).symm ▸ rCap j
  have cc y : mass (guestAt b y) (fun i=>D.weights.actual i y)≤Bcap*m :=
    (D.weights.column_bill y).symm ▸ cCap y
  refine ⟨attach,(fun _ _ h=>D.weights.heavy_actual h),rc,cc,?_⟩
  have hnd := (List.nodup_append.mp chron.nd).1
  have names : ((done.map Prod.fst++fixed).map P.image).Nodup := by
    apply List.pairwise_map.mpr
    exact hnd.imp_of_mem (fun {_ _} am bm ne e=>ne (P.injectiveOn am bm e))
  have ix : centerOccupied P C⊆b.atGuest i := by
    intro y ym
    obtain ⟨p,a⟩ := List.mem_filter.mp ym
    obtain ⟨u,um,e⟩ := List.mem_map.mp p
    have yq : y∈Q := sub (of_decide_eq_true a)
    apply all.mem_iff.mpr
    rcases List.mem_append.mp um with od|ofx
    · rcases (roster_split done u).mp od with os|dw
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨u,os,e⟩)
      · exact False.elim (apart _ (chron.dImage u dw) (e.symm ▸ yq))
    · exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨u,ofx,e⟩,decide_eq_true yq⟩)
  have after := (physical_heavy_counts b D.weights.actual m0 hi
    (fun _ _ h => D.weights.heavy_actual h) rc cc).1 i
  have dn : (centerOccupied P C).Nodup := names.filter _
  have size := Nat.le_trans (dn.length_le_of_subset ix) after
  have bound := (heavy_cubic_budget lo cut).1
  let t := Bcap*(r+1)
  have triple : t≤t*(t*t) := by
    by_cases z : t=0
    · simp [z]
    · have one : 1≤t := by omega
      have sq := Nat.mul_le_mul one one
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left t sq)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans size triple)) bound

end Concrete

section Meaning
variable {T : Tree} {H : Graph w} {fixed : List (Fin T.order)}
variable {Q : List (Fin w)} {m : Nat}
variable {done : List (CoreMove T.order)}
variable {P : PartialEmbedding T.graph H (done.map Prod.fst++fixed)}
variable {b : HeavyPairBook g (Fin w)} {aux : Fin g→List (Fin w×Nat)} {S : Fin w→Nat}

def weightedSites (P : PartialEmbedding T.graph H L) (sites : List (Fin T.order))
    (rate : Fin T.order→Nat) := sites.map (fun u=>(P.image u,rate u))

structure HeavyEnteredRow (i : Fin g) (rate : Fin T.order→Nat)
    (done : List (CoreMove T.order)) (P : PartialEmbedding T.graph H (done.map Prod.fst++fixed))
    (Q : List (Fin w)) (A : WeightedHeavyPrefix b m aux S) : Prop where
  chosen : (A.paid i).Perm (weightedSites P (sampled done) rate)
  exactAux : ((aux i).map Prod.fst).Perm ((fixed.map P.image).filter (fun x=>decide (x∈Q)))

theorem chosen_names {i : Fin g} {rate : Fin T.order→Nat} {A : WeightedHeavyPrefix b m aux S}
    (e : HeavyEnteredRow i rate done P Q A) :
    ((A.paid i).map Prod.fst).Perm ((sampled done).map P.image) := by
  simpa only [weightedSites,List.map_map,Function.comp_def] using e.chosen.map Prod.fst

theorem entered_row_mass {i : Fin g} {rate : Fin T.order→Nat} {A : WeightedHeavyPrefix b m aux S}
    (e : HeavyEnteredRow i rate done P Q A) :
    mass (A.paid i) Prod.snd=mass (sampled done) rate := by
  simpa only [mass,weightedSites,List.map_map,Function.comp_def] using (e.chosen.map Prod.snd).sum_nat

private theorem old_row_grow (u : Fin T.order) (a : Fin w)
    (fresh : u∉done.map Prod.fst++fixed) (free : a∉(done.map Prod.fst++fixed).map P.image)
    (edge : ∀ y∈done.map Prod.fst++fixed,T.graph.Adj u y→H.Adj a (P.image y))
    (rate : Fin T.order→Nat) :
    let f := P.grow u a fresh free edge
    weightedSites f (sampled done) rate=weightedSites P (sampled done) rate ∧
    fixed.map f.image=fixed.map P.image := by
  intro f
  refine ⟨?_,?_⟩
  · unfold weightedSites
    apply List.map_congr_left
    intro v vm
    rw [P.grow_old fresh free edge (List.mem_append_left _ ((roster_split done v).mpr (.inl vm)))]
  · exact List.map_congr_left (fun v vm=>P.grow_old fresh free edge (List.mem_append_right _ vm))

theorem donor_preserves_row {i : Fin g} {rate : Fin T.order→Nat}
    {A : WeightedHeavyPrefix b m aux S} (e : HeavyEnteredRow i rate done P Q A)
    (u : Fin T.order) (a : Fin w)
    (fresh : u∉done.map Prod.fst++fixed) (free : a∉(done.map Prod.fst++fixed).map P.image)
    (edge : ∀ y∈done.map Prod.fst++fixed,T.graph.Adj u y→H.Adj a (P.image y)) :
    HeavyEnteredRow i rate ((u,false)::done) (P.grow u a fresh free edge) Q A := by
  have h := old_row_grow (P:=P) u a fresh free edge rate
  exact ⟨h.1.symm ▸ e.chosen,h.2.symm ▸ e.exactAux⟩

theorem center_preserves_row {i : Fin g} {rate : Fin T.order→Nat}
    {A : WeightedHeavyPrefix b m aux S} (e : HeavyEnteredRow i rate done P Q A)
    (u : Fin T.order) (a : Fin w)
    (fresh : u∉done.map Prod.fst++fixed) (free : a∉(done.map Prod.fst++fixed).map P.image)
    (edge : ∀ y∈done.map Prod.fst++fixed,T.graph.Adj u y→H.Adj a (P.image y))
    (no : a∉b.atGuest i) (freshPair : a∉b.pairBan i) (heavy : largeSite m (rate u)=true) :
    HeavyEnteredRow i rate ((u,true)::done) (P.grow u a fresh free edge) Q
      (A.put i a (rate u) no freshPair heavy) := by
  have h := old_row_grow (P:=P) u a fresh free edge rate
  refine ⟨?_,h.2.symm ▸ e.exactAux⟩
  change ((if i=i then (a,rate u)::A.paid i else A.paid i)).Perm
    (((P.grow u a fresh free edge).image u,rate u)::weightedSites (P.grow u a fresh free edge) (sampled done) rate)
  rw [ite_eq_left rfl,P.grow_self fresh free edge,h.1]
  exact e.chosen.cons _

end Meaning
end BHPT.SmallCore.ExceptionalSelected
