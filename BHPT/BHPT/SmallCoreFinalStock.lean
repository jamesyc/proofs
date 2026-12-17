module
public import BHPT.SmallCoreDiffusePayment
public import BHPT.SmallCoreDiffuseClass

@[expose] public section

/-! Exact left and right degrees of the original copy graph.
On the left pay only the guest's actual number of nonpendant edges.
On the right decompose into the initial owner vertices and actual
positions of the successive trace records. -/
namespace BHPT.SmallCore.DiffuseOwner
open BlockEligibility MultiLeaf SampleFactorial.Tickets
variable {F : Family b}

namespace FullCore
variable {E : State F} (h : FullCore E)

theorem parent_live (e : Copy h.frames) :
    (parentOf h.frames e).2∈E.live (parentOf h.frames e).1 :=
  (h.frames (atCopy h.frames e).1).parentLive _ (atCopy_pending h.frames e)

theorem guest_stock (i : Fin b) :
    (copies h.frames).leftDegree i + (F i).coreGraph.edges.length=(F i).size := by
  let L := (F i).coreLabels.map (fun u => (⟨i,u⟩ : Site F))
  let test (s : Site F) := decide (s.1=i)
  have nd : L.Nodup := List.Pairwise.map _
    (fun _ _ ne same => ne (eq_of_heq (Sigma.mk.inj same).2))
    ((h.live i).nodup (E.distinct i))
  have cover (e : Copy h.frames) (hit : test (parentOf h.frames e)=true) :
      parentOf h.frames e∈L := by
    have m := h.parent_live e
    generalize parentOf h.frames e=s at m hit ⊢
    rcases s with ⟨j,u⟩
    have eq : j=i := of_decide_eq_true hit
    subst j
    exact List.mem_map.mpr ⟨u,(h.live i).mem_iff.mp m,rfl⟩
  change ((List.finRange (tape h.frames).length).filter
    (fun e => test (parentOf h.frames e))).length+_ = _
  rw [h.filtered_stock L nd test cover]
  simpa only [L,mass,List.map_map,Function.comp_def,test,decide_true,↓reduceIte] using
    tip_partition (F i) (h.size i)

theorem guest_band (n T : Nat) (ρ : Rat) (b0 : 0<b) (w0 : 0<ρ*(n:Rat)) (k : Int)
    (classify : ∀ i,sizeClass F ρ n i=k) (core : ∀ i,(F i).coreCount≤T) (i : Fin b) :
    exactMean F-(ρ*(n:Rat)+(T:Rat))≤((copies h.frames).leftDegree i:Rat) ∧
    ((copies h.frames).leftDegree i:Rat)≤exactMean F+(ρ*(n:Rat)+(T:Rat)) := by
  have size := size_near_exactMean F ρ n b0 w0 k classify i
  have id := congrArg (fun m : Nat => (m:Rat)) (h.guest_stock i)
  rw [Rat.natCast_add] at id
  have eq := (F i).core_edge_count ((h.live i).mem_iff.mp (h.anchor i))
  have c := core i
  have cap := Rat.natCast_le_natCast.mpr (show (F i).coreGraph.edges.length≤T by omega)
  have nonneg := Rat.natCast_nonneg (a:=(F i).coreGraph.edges.length)
  constructor <;> grind

end FullCore
open SafePairs Chronology Weighted.Hybrid.TinyTape

/-- A lossless roster of the physically placed guest vertices. -/
structure Roster (S : State F) (L : List (Site F)) : Prop where
  nd : L.Nodup
  ready : ∀ s : Site F,s∈L↔s.2∈S.live s.1

def current (S : State F) : List (Site F) :=
  (List.finRange b).flatMap (fun i => (S.live i).map (fun u => ⟨i,u⟩))

theorem current_roster (S : State F) : Roster S (current S) := by
  constructor
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => List.Pairwise.map _
      (fun _ _ ne same => ne (eq_of_heq (Sigma.mk.inj same).2)) (S.distinct i),?_⟩
    apply (List.nodup_finRange b).imp
    intro i j ne x xm y ym eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ym
    exact ne (congrArg Sigma.fst eq)
  · rintro ⟨i,u⟩
    constructor
    · intro h
      obtain ⟨j,_,m⟩ := List.mem_flatMap.mp h
      obtain ⟨v,vm,eq⟩ := List.mem_map.mp m
      have e : j=i := congrArg Sigma.fst eq
      subst j
      cases eq
      exact vm
    · exact fun h => List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨u,h,rfl⟩⟩

theorem Roster.extend {Q : SampleFactorial.PoolLayout b p} {mode : Mode b}
    {S E : Ledger F r} {W : List (Chronology.Task F p r)} {xs : List (Fin b)}
    {L : List (Site F)} (a : Roster S.block L) (run : Trace Q mode S W xs E) :
    Roster E.block (L++W.map PrefixBills.id) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨a.nd,PrefixBills.ids_nodup run,?_⟩
    intro s sm t tm eq
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp tm
    exact run.no_seed_task k km ((a.ready _).mp (eq ▸ sm))
  · rintro ⟨i,u⟩
    rw [List.mem_append]
    constructor
    · rintro (old|new)
      · exact (run.keeps_original i u ((a.ready _).mp old)).1
      · obtain ⟨s,sm,eq⟩ := List.mem_map.mp new
        let seen (v : Site F) := v.2∈E.block.live v.1
        exact Eq.mp (congrArg seen eq) (SampleSchedule.Plan.run_task_live run s sm)
    · intro m
      by_cases p : u∈S.block.live i
      · exact .inl ((a.ready _).mpr p)
      obtain ⟨s,sm,eq,pay⟩ := run.new_original_has_task i u m p
      refine .inr (List.mem_map.mpr ⟨s,sm,?_⟩)
      cases eq
      exact congrArg (Sigma.mk s.read.guest) pay

def atHost (S : State F) (x : Fin b) (s : Site F) : Nat :=
  if (S.placement s.1).image s.2=x then tipCount (F s.1) s.2 else 0

theorem host_stock {S : State F} (h : FullCore S) (x : Fin b)
    {L : List (Site F)} (a : Roster S L) :
    (copies h.frames).rightDegree x=mass L (atHost S x) := by
  let test (s : Site F) := decide ((S.placement s.1).image s.2=x)
  change ((List.finRange (tape h.frames).length).filter
    (fun e => test (parentOf h.frames e))).length=_
  rw [h.filtered_stock L a.nd test (fun e _ => (a.ready _).mpr (h.parent_live e))]
  simp only [test,decide_eq_true_eq]
  rfl

theorem host_mass_preserved {S E : State F} (x : Fin b)
    {L : List (Site F)} (a : Roster S L) (keep : S.KeepsOriginal E) :
    mass L (atHost E x)=mass L (atHost S x) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  simp only [atHost,(keep s.1 s.2 ((a.ready _).mp sm)).2]

private theorem fixed_slice (S : State F) (x : Fin b) (L : List (Site F)) :
    mass L (atHost S x)=mass (L.filter (fun s => decide ((S.placement s.1).image s.2=x)))
      (fun s => tipCount (F s.1) s.2) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    by_cases e : (S.placement u.1).image u.2=x <;>
      simp [mass,atHost,e] at ih ⊢ <;> exact ih

theorem Prepared.owner_stock {ρ t : Rat} (C : Prepared F t ρ) (x : Fin b)
    (t0 : 0≤t) (ρ0 : 0≤ρ)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t) :
    (mass (current C.initial) (atHost C.initial x):Rat)≤16*ρ*t := by
  let L := (current C.initial).filter
    (fun s => decide ((C.initial.placement s.1).image s.2=x))
  have live (s : Site F) (m : s∈L) : s.2∈C.initial.live s.1 :=
    ((current_roster _).ready _).mp (List.mem_filter.mp m).1
  have placed (s : Site F) (m : s∈L) : (C.initial.placement s.1).image s.2=x :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have nd : (L.map Sigma.fst).Nodup := by
    apply List.pairwise_map.mpr
    apply ((current_roster C.initial).nd.filter _).imp_of_mem
    rintro ⟨i,u⟩ ⟨j,v⟩ hm hn ne eq
    change i=j at eq
    subst j
    have e := (C.initial.placement i).injectiveOn (live _ hm) (live _ hn)
      ((placed _ hm).trans (placed _ hn).symm)
    exact ne (congrArg (Sigma.mk i) e)
  have sub : L.map Sigma.fst ⊆ C.owners x := by
    intro i m
    obtain ⟨⟨j,u⟩,jm,rfl⟩ := List.mem_map.mp m
    have y : u∈C.initial.live j := live _ jm
    by_cases H : ∃ o,C.labels.name o=j
    · obtain ⟨o,rfl⟩ := H
      change C.labels.name o∈(row C.design.trace x).map C.labels.name
      exact List.mem_map.mpr ⟨o,(C.labels.initial_occupied C.design C.supply o x).mp
        (List.mem_map.mpr ⟨u,y,placed _ jm⟩),rfl⟩
    · have diff : j∉C.labels.all := fun h => H ((C.labels.all_iff j).mp h)
      change u∈(C.labels.initial C.design C.supply).live j at y
      rw [C.labels.initial_other C.design C.supply j diff] at y
      contradiction
  have size := nd.length_le_of_subset sub
  rw [List.length_map,show (C.owners x).length=8 from C.labels.roster_count C.design x] at size
  have charge := rowMass_le L (fun s => (tipCount (F s.1) s.2:Rat)) (fun _ => 2*ρ*t)
    (fun s sm => tip _ _ (C.initial_core _ _ (live _ sm)).1)
  rw [rowMass_nat,rowMass_const] at charge
  have cap := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr size)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) ρ0) t0)
  rw [fixed_slice]
  exact Rat.le_trans charge (Rat.le_trans cap (by grind))

end BHPT.SmallCore.DiffuseOwner
