module
public import BHPT.SmallCoreExceptionalSpreadFirst
public import BHPT.SmallCoreSpreadChildren
public import BHPT.SmallCoreExceptionalSpreadSampleDebit
public import BHPT.SmallCoreForestCompose

@[expose] public section

/-! Sequential sampling through every unassisted spread guest. A leaf
invoice and physical-edge invoice survive each choice.  Subsequent
palettes depend on genuinely reached outcomes of the earlier samples. -/
namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSpread
namespace SpreadMarch
variable {w n p b k : Nat} {Q W : List (Fin w)}
abbrev qStop (d : Nat) := d/10^12
abbrev tipStop (n : Nat) := n/(100*10^100)

structure Rates (Q W : List (Fin w)) (n p b k : Nat) : Prop where
  positive : 10^50<p
  active : p≤20*Q.length
  scale : 10^108*(Q.length+b)≤W.length
  spill : 100000*b≤n
  order : 100*10^100≤n
  pay : k≤4*n
  apart : ∀ x∈W,x∉Q
  qnd : Q.Nodup
  wnd : W.Nodup

structure Journal (Q W : List (Fin w)) (n p b k done : Nat) (extra : List (Edge w))
    (book tips : List (Fin w×Nat)) : Prop where
  count : extra.length≤done*b
  qMass : 1000*mass book Prod.snd≤1001*p*done
  qCap : ∀ y,forestLoad book y≤21*p
  qW : ∀ y∈Q,(targetsInto extra W y).length≤forestLoad book y
  wQ : ∀ y∈W,(targetsInto extra Q y).length≤qStop Q.length + qStop Q.length
  wW : ∀ y∈W,(targetsInto extra W y).length≤W.length/10+b
  tMass : mass tips Prod.snd+4*n*Q.length≤tipStop n*(W.length/100)+4*n*done
  tCap : ∀ y,forestLoad tips y≤tipStop n+k/2

def mask (Q W : List (Fin w)) (n : Nat) (extra : List (Edge w)) (tips : List (Fin w×Nat)) :=
  spreadDonorBan extra Q W (busyForest tips (tipStop n)) (qStop Q.length) (W.length/10)

private theorem busy_len {d a h b x y : Nat} (xpos : 10^40≤x)
    (xs : 10^108*(x+b)≤y) (done : a≤x) (amt : d≤a*b)
    (bound : x/10^12*h≤2*d) : 100*h≤y := by
  have l : x≤2*10^12*(x/10^12) := by omega
  have t : x*(100*h)≤x*y := by
    calc
      _ = 100*(x*h) := by ac_rfl
      _ ≤ 100*((2*10^12*(x/10^12))*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)
      _ = 100*(2*10^12*(x/10^12*h)) := by ac_rfl
      _ ≤ 100*(2*10^12*(2*(x*b))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.le_trans amt (Nat.mul_le_mul_right _ done)))))
      _ = x*(100*(2*10^12*(2*b))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_left t (by omega)

theorem width_mask (r : Rates Q W n p b k) {done : Nat} {E : List (Edge w)}
    {book tips : List (Fin w×Nat)} (J : Journal Q W n p b k done E book tips)
    (atMost : done≤Q.length) : 100*(mask Q W n E tips).length≤3*W.length := by
  have s := r.scale
  have a := r.active
  have p0 := r.positive
  have len : 10^40≤Q.length := by omega
  have raw (X : List (Fin w)) (t : Nat) :
      t*(busyForest (incidenceRows E X) t).length≤2*E.length := by
    apply Nat.le_trans (donor_busy_true E X t)
    rw [←mass_const E 2]
    exact DegreeLedger.sum_map_le _ _ _ (by intro e _;split <;> split <;> omega)
  have lo := busy_len len s atMost J.count (raw Q (qStop Q.length))
  have hi := busy_len len s atMost J.count (Nat.le_trans (Nat.mul_le_mul_right _
    (show Q.length/10^12≤W.length/10 by omega)) (raw W (W.length/10)))
  have h := Nat.mul_le_mul_left (4*n) atMost
  have y := J.tMass
  have t : tipStop n*(busyForest tips (tipStop n)).length≤tipStop n*(W.length/100) :=
    Nat.le_trans (busyForest_count ..) (by omega)
  have z := Nat.le_of_mul_le_mul_left t (Nat.div_pos r.order (by decide))
  simp only [mask,spreadDonorBan,List.length_append]
  omega

theorem charge_subset {T : Tree} {A : Graph w} {live : List (Fin T.order)}
    (f : PartialEmbedding T.graph A live) (sub : live⊆T.coreLabels) :
    (f.payment (fun _ => true)).length≤T.coreGraph.edges.length ∧
    ∀ u,(T.graph.induce live).degree u≤T.coreGraph.degree u := by
  have h : (T.graph.induce live).edges⊆T.coreGraph.edges := by
    intro e em
    obtain ⟨a,c,d⟩ := (Graph.mem_induce ..).mp em
    exact (Graph.mem_induce ..).mpr ⟨a,sub c,sub d⟩
  constructor
  · rw [PartialEmbedding.payment_length,PartialEmbedding.ownedSource]
    exact Nat.le_trans (List.length_filter_le ..) ((T.graph.induce live).nodup.length_le_of_subset h)
  intro u
  have nd := (T.graph.induce live).nodup.filter (fun e => decide (u=e.low ∨ u=e.high))
  exact List.Nodup.length_le_of_subset nd (fun _ hm => List.mem_filter.mpr
    ⟨h (List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2⟩)

theorem replay_incr {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (prior : List (Edge w)) (P : PartialEmbedding G H live)
    (owner : Edge v→Bool) (Q W : List (Fin w)) (threshold bump : Nat)
    (priorBound : ∀ x∈W,(targetsInto prior Q x).length≤threshold+bump)
    (avoidBusy : ∀ u∈live,P.image u∈W→
      P.image u∉busyForest (incidenceRows prior Q) threshold)
    (cap : ((live.map P.image).filter (fun y => decide (y∈Q))).length≤bump) :
    ∀ x∈W,(targetsInto (prior++P.payment owner) Q x).length≤threshold+bump := by
  intro x xW
  rw [target_into_append,List.length_append]
  have oldcap := priorBound x xW
  let R := targetsInto (P.payment owner) Q x
  have nd : R.Nodup := (debit_targets_nodup (P.payment_nodup owner) x).filter _
  have sub : R⊆(live.map P.image).filter (fun y => decide (y∈Q)) := by
    intro y ym
    obtain ⟨⟨_,_,v,vm,_,e,_⟩,yQ⟩ := actual_debit_contact P owner ym
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,vm,e⟩,decide_eq_true yQ⟩
  have adds := Nat.le_trans (nd.length_le_of_subset sub) cap
  change R.length≤bump at adds
  change (targetsInto prior Q x).length+R.length≤_
  by_cases empty : R=[]
  · simp [empty,oldcap]
  · obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil R empty
    obtain ⟨⟨u,um,_,_,eq,_,_⟩,_⟩ := actual_debit_contact P owner ym
    have free : x∉busyForest (incidenceRows prior Q) threshold :=
      eq ▸ avoidBusy u um (eq.symm ▸ xW)
    have lt : (targetsInto prior Q x).length<threshold := by
      apply Nat.lt_of_not_ge
      intro g
      apply free
      refine List.mem_filter.mpr ⟨List.mem_finRange x,decide_eq_true ?_⟩
      rw [incidence_into prior Q x]
      exact g
    omega

variable {T : Tree} {H : Graph w} {live : List (Fin T.order)}
    (f : PartialEmbedding T.graph H live)

noncomputable def portion (W : List (Fin w)) :=
  (live.filter (fun u => decide (f.image u∈W))).map fun u => (f.image u,tipCount T u)

theorem portion_mass (nd : live.Nodup) (inc : live⊆T.coreLabels)
    (large : 2≤T.size) : mass (portion f W) Prod.snd≤T.size := by
  let D := live.filter (fun u => decide (f.image u∈W))
  have sub : D⊆T.coreLabels := fun _ h => inc (List.mem_filter.mp h).1
  have dnd : D.Nodup := nd.filter _
  have clean : T.coreLabels.Nodup := (List.nodup_finRange _).filter _
  have perm : D.Perm (T.coreLabels.filter (fun u => decide (u∈D))) := by
    apply (List.perm_ext_iff_of_nodup dnd (clean.filter _)).mpr
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun a => ⟨sub a,a⟩,And.right⟩
  rw [portion,bill_sum]
  change (D.map (tipCount T)).sum≤T.size
  rw [(perm.map _).sum_nat,DegreeLedger.sum_filter_as_weight]
  exact Nat.le_trans (DegreeLedger.sum_map_le T.coreLabels _ (tipCount T)
    (by intro i _; split <;> omega)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (tip_partition T large)))

theorem portion_advance (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (ndL : live.Nodup)
    (prior : ∀ y,forestLoad bill y≤threshold+bump)
    (cap : ∀ u∈live,f.image u∈W→tipCount T u≤bump)
    (avoid : ∀ u∈live,f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (portion f W++bill) y≤threshold+bump := by
  intro y
  let L := live.filter (fun u => decide (f.image u∈W))
  have core (u) (hm : u∈L) := (List.mem_filter.mp hm).1
  have palace (u) (hm : u∈L) : f.image u∈W := of_decide_eq_true (List.mem_filter.mp hm).2
  have inject : (L.map f.image).Nodup := by
    apply List.pairwise_map.mpr
    have nd : L.Nodup := ndL.filter _
    apply nd.imp_of_mem
    intro u v um vm diff eq
    exact diff (f.injectiveOn (core u um) (core v vm) eq)
  have each := bill_single_cap L f.image (tipCount T) inject bump
    (fun u hm => cap u (core u hm) (palace u hm)) y
  change mass (portion f W++bill) (fun row => if row.1=y then row.2 else 0)≤_
  rw [mass_append_exact]
  change forestLoad (portion f W) y+forestLoad bill y≤_
  by_cases hit : y∈L.map f.image
  · obtain ⟨u,um,eq⟩ := List.mem_map.mp hit
    have no := avoid u (core u um) (palace u um)
    have lt : forestLoad bill y<threshold := by
      apply Nat.lt_of_not_ge
      intro h
      exact no (eq.symm ▸ List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
    change forestLoad (portion f W) y≤bump at each
    omega
  · have zero : forestLoad (portion f W) y=0 := by
      unfold forestLoad portion mass
      rw [List.map_map]
      change ((L.map (fun u => if f.image u=y then tipCount T u else 0))).sum=0
      rw [List.map_congr_left (g:=fun _ => (0:Nat))]
      · simpa only [mass,Nat.zero_mul] using (mass_const L 0)
      · exact fun u hm => ite_eq_right (fun eq => hit (List.mem_map.mpr ⟨u,hm,eq⟩))
    rw [zero,Nat.zero_add]
    exact prior y

theorem cost_advance (cost : Fin T.order→Nat) (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (ndL : live.Nodup)
    (prior : ∀ y,forestLoad bill y≤threshold+bump)
    (cap : ∀ u∈live,f.image u∈W→cost u≤bump)
    (avoid : ∀ u∈live,f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (prepay f W cost++bill) y≤threshold+bump := by
  intro y
  let L := live.filter (fun u => decide (f.image u∈W))
  have core (u) (hm : u∈L) := (List.mem_filter.mp hm).1
  have palace (u) (hm : u∈L) : f.image u∈W := of_decide_eq_true (List.mem_filter.mp hm).2
  have inject : (L.map f.image).Nodup := by
    apply List.pairwise_map.mpr
    have nd : L.Nodup := ndL.filter _
    apply nd.imp_of_mem
    intro u v um vm diff eq
    exact diff (f.injectiveOn (core u um) (core v vm) eq)
  have each := bill_single_cap L f.image (cost) inject bump
    (fun u hm => cap u (core u hm) (palace u hm)) y
  change mass (prepay f W cost++bill) (fun row => if row.1=y then row.2 else 0)≤_
  rw [mass_append_exact]
  change forestLoad (prepay f W cost) y+forestLoad bill y≤_
  by_cases hit : y∈L.map f.image
  · obtain ⟨u,um,eq⟩ := List.mem_map.mp hit
    have no := avoid u (core u um) (palace u um)
    have lt : forestLoad bill y<threshold := by
      apply Nat.lt_of_not_ge
      intro h
      exact no (eq.symm ▸ List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
    change forestLoad (prepay f W cost) y≤bump at each
    omega
  · have zero : forestLoad (prepay f W cost) y=0 := by
      unfold forestLoad prepay mass
      rw [List.map_map]
      change ((L.map (fun u => if f.image u=y then cost u else 0))).sum=0
      rw [List.map_congr_left (g:=fun _ => (0:Nat))]
      · simpa only [mass,Nat.zero_mul] using (mass_const L 0)
      · exact fun u hm => ite_eq_right (fun eq => hit (List.mem_map.mpr ⟨u,hm,eq⟩))
    rw [zero,Nat.zero_add]
    exact prior y


noncomputable def clipped (T : Tree) (d : Nat) (u : Fin T.order) :=
  min (T.coreGraph.degree u) (qStop d)
theorem clipped_mass (nd : live.Nodup) (sub : live⊆T.coreLabels) (d : Nat) :
    mass (prepay f W (clipped T d)) Prod.snd≤2*T.coreGraph.edges.length := by
  rw [prepay,bill_sum]
  have S := T.coreGraph.degree_sum T.coreLabels ((List.nodup_finRange _).filter _)
    (fun e em => ((T.graph.mem_induce T.coreLabels e).mp em).2)
  rw [←S]
  exact Nat.le_trans (DegreeLedger.sum_map_le _ _ T.coreGraph.degree
    (fun _ _ => Nat.min_le_left _ _)) (mass_sub (nd.filter _) ((List.nodup_finRange _).filter _)
      (fun _ hm => sub (List.mem_filter.mp hm).1) _)

theorem clipped_rescale {a d b : Nat} (ha : a≤b) :
    d*a ≤ (d+b)*min a d := by
  by_cases small : a≤d
  · rw [Nat.min_eq_left small]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.min_eq_right (by omega),Nat.mul_comm (d+b)]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem single_price (L : List (Fin T.order)) (x : Fin w) {u : Fin T.order}
    (hm : u∈L) (eq : f.image u=x) :
    tipCount T u≤forestLoad (L.map fun v => (f.image v,tipCount T v)) x := by
  induction L with
  | nil => simp at hm
  | cons v L ih =>
    change tipCount T u≤(if f.image v=x then tipCount T v else 0)+forestLoad _ x
    rcases List.mem_cons.mp hm with rfl|h
    · rw [ite_eq_left eq]; exact Nat.le_add_right _ _
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem step {done : Nat} {E : List (Edge w)} {book tips : List (Fin w×Nat)}
    (r : Rates Q W n p b k) (J : Journal Q W n p b k done E book tips)
    (L : List (Fin T.order)) (ld : L.Nodup) (ls : L⊆live)
    (nd : live.Nodup) (inc : live⊆T.coreLabels)
    (size : 2≤T.size) (maxSize : T.size≤4*n)
    (small : live.length≤b) (edges : T.coreGraph.edges.length≤b)
    (count : L.length≤qStop Q.length)
    (massBound : 1000*mass L (tipCount T)≤1001*p)
    (centerCost : ∀ u∈L,tipCount T u≤p ∧ T.coreGraph.degree u≤tipCount T u)
    (tipCost : ∀ u∈live,tipCount T u≤k/2)
    (center : ∀ u∈L,f.image u∈Q ∧ f.image u∉busyForest book (20*p))
    (donor : ∀ u∈live,u∉L → f.image u∈W ∧ f.image u∉mask Q W n E tips) :
    Journal Q W n p b k (done+1) (E++f.payment (fun _ => true))
      ((L.map fun u => (f.image u,tipCount T u))++book) (portion f W++tips) := by
  have h := charge_subset f inc
  have image (u) (hu : u∈live) (q : f.image u∈Q) : u∈L :=
    Classical.byContradiction (fun ne => r.apart _ (donor u hu ne).1 q)
  have allowed (u) (hu : u∈live) (z : f.image u∈W) : f.image u∉mask Q W n E tips :=
    (donor u hu (fun hl => r.apart _ z (center u hl).1)).2
  have lsnd : (L.map f.image).Nodup := List.pairwise_map.mpr
    (ld.imp_of_mem fun ac dc ne eq => ne (f.injectiveOn (ls ac) (ls dc) eq))
  constructor
  · rw [List.length_append,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add J.count (Nat.le_trans h.1 edges)
  · rw [mass_append_exact,bill_sum,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have := J.qMass
    omega
  · exact bill_append_cap _ L _ _ _ J.qCap lsnd (fun u h => (centerCost u h).1)
      (fun u h => (center u h).2)
  · intro x xm
    rw [target_into_append,List.length_append,forestLoad,mass_append_exact,Nat.add_comm]
    refine Nat.add_le_add ?_ (J.qW x xm)
    apply Nat.le_trans (List.length_filter_le ..)
    by_cases found : x∈live.map f.image
    · obtain ⟨u,um,eq⟩ := List.mem_map.mp found
      have ul := image u um (eq.symm ▸ xm)
      exact Nat.le_trans (f.payment_debit_charge _ um eq) (Nat.le_trans (h.2 u)
        (Nat.le_trans (centerCost u ul).2 (single_price f L x ul eq)))
    rw [f.payment_debit_zero _ (fun u um eq => found (List.mem_map.mpr ⟨u,um,eq⟩))]
    exact Nat.zero_le _
  · apply replay_incr E f _ _ _ _ _ J.wQ
    · exact fun u um yw z => allowed u um yw (by simp [mask,spreadDonorBan,z])
    rw [List.filter_map,List.length_map]
    apply Nat.le_trans _ count
    exact List.Nodup.length_le_of_subset (nd.filter _) (fun _ h =>
      image _ (List.mem_filter.mp h).1 (of_decide_eq_true (List.mem_filter.mp h).2))
  · apply replay_incr E f _ _ _ _ _ J.wW
    · exact fun u um yw z => allowed u um yw (by simp [mask,spreadDonorBan,z])
    exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_map]; exact small)
  · rw [mass_append_exact,Nat.mul_succ]
    have zz := portion_mass (W:=W) f nd inc size
    have := J.tMass
    omega
  · exact portion_advance f _ _ _ nd J.tCap (fun u h _ => tipCost u h)
      (fun u um yw z => allowed u um yw (by simp [mask,spreadDonorBan,z]))

end SpreadMarch
open SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)

structure SpreadHyp (k : Nat) : Prop where
  scale : Scale n R δ
  ok : Accepted G n R (kept F m D)
  sourceSize : ∀ x∈spreadLabels Z A,(Z.exceptionalFamily x).size≤4*n
  sourceTip : ∀ x∈spreadLabels Z A,∀ u∈(Z.exceptionalFamily x).coreLabels,
    tipCount (Z.exceptionalFamily x) u≤k/2
  rates : SpreadMarch.Rates (spreadLabels Z A) Z.restLabels n p (coreBudget n R) k
  real : A.DonorStock Z
  init : A.DonorBound Z

structure SpreadState (k t : Nat) where
  prior : List (Edge (m+1+p))
  E : List (Edge (m+1+p))
  book : List (Fin (m+1+p)×Nat)
  tips : List (Fin (m+1+p)×Nat)
  child : Meter (m+1+p)
  valid : child.Valid p A.U.length t
  clip : List (Fin (m+1+p)×Nat)
  clipMass : mass clip Prod.snd≤2*(t*coreBudget n R)
  clipCap : ∀ y,forestLoad clip y≤qStop (spreadLabels Z A).length+qStop (spreadLabels Z A).length
  stage : Z.EarlyRun Z.hostGraph Z.internalDebits prior
  eq : prior=A.last++E
  journal : Journal (spreadLabels Z A) Z.restLabels n p (coreBudget n R) k t E book tips

variable {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)
noncomputable abbrev leads := (S.timeline x hx).lead
noncomputable abbrev centers := (leads Z A S hx).filter (sampleMarker Z A S hx)
noncomputable abbrev occ := (spreadMoves (leads Z A S hx) (sampleMarker Z A S hx))
noncomputable abbrev walls := mask (spreadLabels Z A) Z.restLabels n B.E B.tips++B.child.ban p A.U.length++busyForest B.clip (qStop (spreadLabels Z A).length)

include r in
theorem lead_rates :
    (leads Z A S hx).Nodup ∧ (leads Z A S hx)⊆(Z.exceptionalFamily x).coreLabels ∧
    (leads Z A S hx).length≤coreBudget n R ∧
    (centers Z A S hx).length≤qStop (spreadLabels Z A).length ∧
    1000*mass (centers Z A S hx) (tipCount (Z.exceptionalFamily x))≤1001*p ∧
    ∀ u∈centers Z A S hx,tipCount (Z.exceptionalFamily x) u≤p ∧
      (Z.exceptionalFamily x).coreGraph.degree u≤tipCount (Z.exceptionalFamily x) u := by
  let T := Z.exceptionalFamily x
  let L := leads Z A S hx
  let marker := sampleMarker Z A S hx
  let J := S.source x hx
  have xu := label_sub Z A.M .spread hx
  let base := A.M.original x xu
  have auxSub : J.sample++J.extra⊆base.roster :=
    fun _ h => J.support (List.mem_append_left _ h)
  have cs := (Z.exceptional_profile r.scale r.ok A.peel.remain x xu).2.2.1
  have nd := (S.timeline x hx).core.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have leadND := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have leadCore : L⊆T.coreLabels := fun _ h => (S.timeline x hx).core.mem_iff.mp
    (List.mem_append_left _ (List.mem_append_left _ h))
  have perm : (centers Z A S hx).Perm J.sample := (S.timeline x hx).sampleExact
  have h := J.sampleWeight.2
  have share : 1000*mass (centers Z A S hx) (tipCount T)≤1001*p := by
    unfold mass; rw [(perm.map _).sum_nat]; exact h
  refine ⟨leadND,leadCore,Nat.le_trans (leadND.length_le_of_subset leadCore) cs,?_,share,?_⟩
  · have one := DegreeLedger.sum_map_le J.sample (fun _ => 10^50) (tipCount T)
      (fun u h => (base.bounds u (auxSub (List.mem_append_left _ h))).1)
    change mass J.sample (fun _ => 10^50)≤mass J.sample (tipCount T) at one
    rw [mass_const] at one
    rw [perm.length_eq]
    change 1000*mass J.sample (tipCount T)≤1001*p at h
    have a := r.rates.active
    unfold qStop
    omega
  intro u hu
  have um := auxSub (List.mem_append_left _ (perm.mem_iff.mp hu))
  refine ⟨Nat.le_of_lt ((spread_case Z A.M hx).1 u um),?_⟩
  have bd := (base.bounds u um).2.2
  have tiny := r.rates.spill
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans bd
    (Nat.mul_le_mul_right _ (by omega : 100*coreBudget n R≤n))) r.scale.npos
abbrev SpreadOffer := SampleCore (Z.exceptionalFamily x) (Z.internalDebits++B.prior)
  (centers Z A S hx) (spreadLabels Z A) Z.restLabels (busyForest B.book (20*p))
  (walls Z A B) (spreadFloor (spreadLabels Z A).length) x (leads Z A S hx) (sampleMarker Z A S hx)

include r in
theorem spread_offer (ht : t≤(spreadLabels Z A).length) :
    Nonempty (SpreadOffer Z A S B hx) := by
  let T := Z.exceptionalFamily x
  let L := leads Z A S hx
  let Q := spreadLabels Z A
  let W := Z.restLabels
  let marker := sampleMarker Z A S hx
  let J := S.source x hx
  let b := coreBudget n R
  let dLoss := 2*(W.length/10+b)
  have xu := label_sub Z A.M .spread hx
  let base := A.M.original x xu
  have auxSub : J.sample++J.extra⊆base.roster :=
    fun _ h => J.support (List.mem_append_left _ h)
  obtain ⟨lnd,_,fit,count,_,_⟩ := lead_rates Z A S r hx
  have leadOrder := (List.pairwise_append.mp (List.pairwise_append.mp (S.timeline x hx).order).1).1
  have huge : 10^108*(Q.length+b)≤W.length := r.rates.scale
  have active : p≤20*Q.length := r.rates.active
  have pp := S.positive
  have bill := Nat.le_trans B.journal.qMass (Nat.mul_le_mul_left _ ht)
  have small := width_mask r.rates B.journal ht
  have mpos : 0<A.U.length := List.length_pos_of_mem xu
  have child := B.valid.length pp mpos
  have clip : 100*(busyForest B.clip (qStop Q.length)).length≤W.length :=
    busy_len (by have := r.rates.positive;omega : 10^40≤Q.length) huge ht (Nat.le_refl _)
      (Nat.le_trans (busyForest_count ..) B.clipMass)
  have masked : 100*(walls Z A B).length≤4*W.length+100*Q.length := by
    rw [walls,List.length_append,List.length_append]
    have ch := Nat.le_trans child ht
    change 100*(mask Q W n B.E B.tips).length≤3*W.length at small
    unfold Q W at *
    omega
  have reserve : 1+(walls Z A B).length+b+dLoss≤W.length := by unfold dLoss;omega
  have enough : 0<spreadFloor Q.length := by unfold spreadFloor; omega
  have slots : 1000*((centers Z A S hx).length+(qStop Q.length+qStop Q.length))≤Q.length := by
    change (centers Z A S hx).length≤qStop Q.length at count
    unfold qStop at *
    omega
  have cSep : ∀ u,marker u=true→∀ v,marker v=true→¬T.graph.Adj u v := by
    intro u hu v hv
    exact base.independent u (auxSub (of_decide_eq_true hu)) v (auxSub (of_decide_eq_true hv))
  let room := spread_sample_room Q W (walls Z A B) B.book p (centers Z A S hx).length b
    (qStop Q.length+qStop Q.length) dLoss pp bill slots reserve r.rates.apart S.labelND r.rates.wnd
  let start := empty_spread_start T (debitForest (Edge.graphComplete (m+1+p)) (Z.internalDebits++B.prior)) x
  obtain ⟨C,h₁,h₂⟩ := build_actual_run room marker base.root start (spreadMoves L marker)
    (by intro a h; obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; rfl)
    (by rw [spread_move_sites]; exact lnd)
    (by rw [spread_move_sites]; exact leadOrder)
    (by simpa only [spreadMoves,List.length_map] using fit)
    (by rw [spread_sample_sites]; exact Nat.le_refl _) enough (by simp) cSep
    (by
      intro y yw
      rw [B.eq,←List.append_assoc,target_into_append,
        Z.native_spread_stock A r.real active y yw,List.nil_append]
      exact B.journal.wQ y yw)
    (by
      intro y yw
      unfold dLoss
      rw [B.eq,←List.append_assoc,target_into_append,List.length_append,Nat.two_mul]
      exact Nat.add_le_add (r.init y yw) (B.journal.wW y yw))
    (by
      intro y yq
      rw [B.eq,←List.append_assoc,target_into_append,
        Z.native_spread_reverse_stock A yq r.real active,List.nil_append]
      exact Nat.le_trans (B.journal.qW y yq) (Nat.le_trans (B.journal.qCap y) (by unfold dLoss;omega)))
    (by simp)
  exact ⟨⟨rfl,C,h₁,h₂⟩⟩

structure SpreadReceipt (tr : List (Fin (m+1+p))) where
  f : PartialEmbedding (Z.exceptionalFamily x).graph (debitForest Z.hostGraph (Z.internalDebits++B.prior))
    (finalLive [] (occ Z A S hx))
  stop : Z.SpreadState A k (t+1)
  hits : (centers Z A S hx).map f.image=tr
  center : ∀ u∈centers Z A S hx,f.image u∈spreadLabels Z A ∧ f.image u∉busyForest B.book (20*p)
  donor : ∀ u∈donorSites (occ Z A S hx),f.image u∈Z.restLabels ∧ f.image u∉walls Z A B
  log : stop.prior=B.prior++f.payment (fun _ => true)
  spare : stop.E=B.E++f.payment (fun _ => true)
  invoice : stop.book=((centers Z A S hx).map fun u =>
    (f.image u,tipCount (Z.exceptionalFamily x) u))++B.book
  donorInvoice : stop.tips=portion f Z.restLabels++B.tips
  clipInvoice : stop.clip=prepay f Z.restLabels (clipped (Z.exceptionalFamily x) (spreadLabels Z A).length)++B.clip
  childInvoice : stop.child=nextMeter f Z.restLabels B.child
    (A.M.original x (label_sub Z A.M .spread hx)).root
    ((S.source x hx).sample++(S.source x hx).extra) (S.source x hx).chosen

include r in
theorem spread_take (C : SpreadOffer Z A S B hx) (tr) (hit : C.R.law.Reached tr) :
    Nonempty (SpreadReceipt Z A S B hx tr) := by
  obtain ⟨f,eq,center,donor,_⟩ := C.pay_sample B.journal.qCap (lead_rates Z A S r hx).1
    (tipCount (Z.exceptionalFamily x)) (fun u hu => ((lead_rates Z A S r hx).2.2.2.2.2 u hu).1) tr hit
  have ⟨nd,sub,fit,count,price,safe⟩ := lead_rates Z A S r hx
  have live : finalLive [] (occ Z A S hx)=(leads Z A S hx).reverse := by
    simp only [occ,finalLive,List.map_reverse,List.append_nil,spread_move_sites]
  have ln : (finalLive [] (occ Z A S hx)).Nodup := by rw [live]; exact (List.reverse_perm _).nodup_iff.mpr nd
  have lc : finalLive [] (occ Z A S hx)⊆(Z.exceptionalFamily x).coreLabels := by
    rw [live];exact List.Subset.trans (List.reverse_perm _).subset sub
  have cl : centers Z A S hx⊆finalLive [] (occ Z A S hx) := by
    rw [live];exact fun _ h => List.mem_reverse.mpr (List.mem_filter.mp h).1
  have dn (u) (um : u∈finalLive [] (occ Z A S hx)) (h : u∉centers Z A S hx) :
      f.image u∈Z.restLabels ∧ f.image u∉walls Z A B := by
    apply donor
    rw [finalLive,List.append_nil,List.map_reverse,List.mem_reverse] at um
    exact ((roster_split _ u).mp um).resolve_left (by rw [occ,spread_sample_sites];exact h)
  have placed (u) (um : u∈finalLive [] (occ Z A S hx)) : f.image u∈Z.outerLabels := by
    by_cases h : u∈centers Z A S hx
    · exact List.mem_append_left _ (List.mem_append_left _
        (A.peel.remain (label_sub Z A.M .spread (center u h).1)))
    exact List.mem_append_right _ (dn u um h).1
  have profile := Z.exceptional_profile r.scale r.ok A.peel.remain x (label_sub Z A.M .spread hx)
  have J := SpreadMarch.step f r.rates B.journal (centers Z A S hx) (nd.filter _) cl ln lc
    profile.1 (r.sourceSize x hx) (by rw [live,List.length_reverse];exact fit)
    profile.2.2.2 count price safe (fun u h => r.sourceTip x hx u (lc h)) center
    (fun u h ne => ⟨(dn u h ne).1,fun ban => (dn u h ne).2 (List.mem_append_left _ (List.mem_append_left _ ban))⟩)
  let src := S.source x hx
  have split := List.nodup_append.mp src.distinct
  have a : mass (src.sample++src.extra) (tipCount (Z.exceptionalFamily x))≤101*p := by
    have up := src.auxWeight.2
    have lt := Nat.div_le_self p AuxiliaryJ
    omega
  have s : mass src.chosen (tipCount (Z.exceptionalFamily x))≤10021*A.U.length := by
    have up := src.chosenWeight.2
    have sub := S.labelND.length_le_of_subset (label_sub Z A.M .spread)
    have act := r.rates.active
    rw [show Z.exceptionPassive.length=p by simp [exceptionPassive]] at up
    omega
  have valid := nextMeter_ok f Z.restLabels B.valid ln
    (A.M.original x (label_sub Z A.M .spread hx)).root _ _ split.1 split.2.1 a s (by
      intro u um yw hit
      have ne : u∉centers Z A S hx := fun h => r.rates.apart _ yw (center u h).1
      exact (dn u um ne).2 (List.mem_append_left _ (List.mem_append_right _ hit)))
  let cost := clipped (Z.exceptionalFamily x) (spreadLabels Z A).length
  have cm : mass (prepay f Z.restLabels cost++B.clip) Prod.snd≤2*((t+1)*coreBudget n R) := by
    rw [mass_append_exact,Nat.add_mul,Nat.one_mul]
    have cc := clipped_mass (W:=Z.restLabels) f ln lc (spreadLabels Z A).length
    have csum := B.clipMass
    have cz := profile.2.2.2
    unfold cost
    omega
  have cb := cost_advance f cost _ _ _ ln B.clipCap (fun _ _ _ => Nat.min_le_right _ _) (by
    intro u um yw hit
    have ne : u∉centers Z A S hx := fun h => r.rates.apart _ yw (center u h).1
    exact (dn u um ne).2 (List.mem_append_right _ hit))
  let B' : Z.SpreadState A k (t+1) := ⟨_,_,_,_,_,valid,_,cm,cb,.add _ B.stage _ _ f (fun _ => true) (.outer placed),
    (congrArg (fun v => v++f.payment (fun _ => true)) B.eq).trans (List.append_assoc ..),J⟩
  exact ⟨⟨f,B',eq,center,donor,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

abbrev SpreadID := {x // x∈spreadLabels Z A}
noncomputable def sampleTotal : List (SpreadID Z A)→Nat
  | [] => 0
  | i::l => sampleTotal l+(sampled (occ Z A S i.property)).length

inductive SpreadHistory : {t : Nat} → Z.SpreadState A k t →
    List (SpreadID Z A) → List (Fin (m+1+p)) → Type
  | nil {a} (B : Z.SpreadState A k a) : SpreadHistory B [] []
  | step {a} {B : Z.SpreadState A k a} {i : SpreadID Z A} {tail} {first rest}
      (receipt : SpreadReceipt Z A S B i.property first)
      (next : SpreadHistory receipt.stop tail rest) :
      SpreadHistory B (i::tail) (first++rest)

include r in
theorem spread_march (ids : List (SpreadID Z A)) (room : t+ids.length≤(spreadLabels Z A).length) :
    ∃ law : ForestRun (m+1+p) (sampleTotal Z A S ids),
      law.enough (spreadFloor (spreadLabels Z A).length) ∧
      ∀ tr,law.Reached tr→ Nonempty (SpreadHistory Z A S B ids tr) := by
  induction ids generalizing t with
  | nil =>
    refine ⟨.finished,trivial,?_⟩
    intro tr hit
    cases hit
    exact ⟨.nil B⟩
  | cons i tail ih =>
    rw [List.length_cons] at room
    obtain ⟨C⟩ := spread_offer Z A S r B i.property (by omega)
    let receipt := fun tr (h : C.R.law.Reached tr) => Classical.choice (spread_take Z A S r B i.property C tr h)
    have cont := fun tr (h : C.R.law.Reached tr) => ih (receipt tr h).stop (by omega)
    let follow := fun tr h => Classical.choose (cont tr h)
    have spec := fun tr h => Classical.choose_spec (cont tr h)
    refine ⟨C.R.law.thenReached follow,ForestRun.then_enough follow _
      (C.R.stock_of_local _ _ C.stock).1 (fun tr h => (spec tr h).1),?_⟩
    intro tr hit
    obtain ⟨first,reached,rest,later,rfl⟩ := ForestRun.then_reached follow tr hit
    obtain ⟨H⟩ := (spec first reached).2 rest later
    exact ⟨.step (receipt first reached) H⟩

def spread_begin (tips : List (Fin (m+1+p)×Nat))
    (size : mass tips Prod.snd+4*n*(spreadLabels Z A).length≤tipStop n*(Z.restLabels.length/100))
    (cap : ∀ y,forestLoad tips y≤tipStop n+k/2) :
    Z.SpreadState A k 0 where
  prior := A.last
  E := []
  book := []
  tips := tips
  child := ⟨[],[]⟩
  valid := ⟨Nat.zero_le _,Nat.zero_le _,fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩
  clip := []
  clipMass := Nat.zero_le _
  clipCap := fun _ => Nat.zero_le _
  stage := A.chronology
  eq := (List.append_nil _).symm
  journal := by
    refine ⟨Nat.zero_le _,Nat.zero_le _,fun _ => Nat.zero_le _,fun _ _ => Nat.zero_le _,
      fun _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _,?_,cap⟩
    simpa only [Nat.mul_zero,Nat.add_zero] using size

include r in
theorem spread_all (tips : List (Fin (m+1+p)×Nat))
    (size : mass tips Prod.snd+4*n*(spreadLabels Z A).length≤tipStop n*(Z.restLabels.length/100))
    (cap : ∀ y,forestLoad tips y≤tipStop n+k/2) :
    ∃ law : ForestRun (m+1+p) (sampleTotal Z A S (spreadLabels Z A).attach),
      law.enough (spreadFloor (spreadLabels Z A).length) ∧
      ∀ tr,law.Reached tr→ Nonempty (SpreadHistory Z A S (spread_begin Z A tips size cap)
        (spreadLabels Z A).attach tr) :=
  spread_march Z A S r (spread_begin Z A tips size cap) _ (by simp)

end BHPT.SmallCore.Regular.Layout
