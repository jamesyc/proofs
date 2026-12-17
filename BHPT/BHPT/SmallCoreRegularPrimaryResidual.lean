module
public import BHPT.SmallCoreRegularPrimaryOrientation

@[expose] public section

/-! Exact physical outgoing/skip roster after ordinary blocks are set
aside. This is a capacity theorem, not an assumption that a list of
primary leaves has already been assigned to these heads. -/
namespace BHPT.SmallCore.Regular
variable {F : Family g} {n m r p d : Nat} {δ β : Rat} {D : List (Fin g)}

def originalBin (F : Family g) (m : Nat) (x : Fin (m+1)) : List (Fin g) :=
  (List.finRange g).filter (fun i => decide (slot F m i=x))

theorem primary_bin_charge (x : Fin (m+1))
    (root : (i : Fin g)→Fin (F i).order) (sites : (i : Fin g)→List (Fin (F i).order))
    (nd : ∀ i∈originalBin F m x,(sites i).Nodup)
    (away : ∀ i∈originalBin F m x,root i∉sites i) :
    mass (originalBin F m x) (fun i => (primaryUncharged (F i).graph (root i) (sites i)).length)+
      mass (originalBin F m x) (fun i => (sites i).length)≤load F m x := by
  rw [←mass_add]
  have charge := DegreeLedger.sum_map_le (originalBin F m x) _ (sizes F)
      (fun i im => primary_charge (F i) (root i) (sites i) (nd i im) (away i im))
  have load_eq : mass (originalBin F m x) (sizes F)=load F m x := by
    unfold mass originalBin
    rw [DegreeLedger.sum_filter_as_weight]
    simp only [decide_eq_true_eq,binLoad,Series,List.finRange,List.map_ofFn,Function.comp_def]
  rw [←load_eq]
  exact charge

namespace Layout
variable {G : Family (m+1)} {qual : Fin (m+1)→Bool} (Z : Layout G F D n r δ β p qual)

abbrev activeHost (p : Nat) (x : Fin (m+1)) : Fin (m+1+p) := x.castAdd p

def primaryLabels (F : Family g) (m p : Nat) (D : List (Fin g)) : List (Fin (m+1+p)) :=
  (excluded F m D).map (activeHost p)

def donorLabels : List (Fin (m+1+p)) := Z.chosen.donors.flatten.map (activeHost p)

def activeFringe : List (Fin (m+1)) :=
  excluded F m D++(Z.chosen.donors.flatten++Z.roster.debris)

def fringeLabels : List (Fin (m+1+p)) :=
  (Z.activeFringe.map (activeHost p))++((List.finRange p).map (fun x => x.natAdd (m+1)))

def ordinaryLabels : List (Fin (m+1+p)) :=
  Z.chosen.regular.flatten.map (activeHost p)

private theorem active_injective {x y : Fin (m+1)} (e : activeHost p x=activeHost p y) : x=y :=
  Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) e)

theorem active_fringe_nodup : Z.activeFringe.Nodup := by
  have nd := Z.original_labels.nodup_iff.mpr (List.nodup_finRange _)
  have sub : Z.activeFringe.Sublist
      (excluded F m D++(Z.chosen.donors.flatten++Z.chosen.regular.flatten++Z.roster.debris)) := by
    unfold activeFringe
    repeat rw [List.append_assoc]
    exact ((List.sublist_append_right _ _).append_left _).append_left _
  exact sub.nodup nd

theorem fringe_nodup : Z.fringeLabels.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (active_injective eq)) Z.active_fringe_nodup,
    List.Pairwise.map _ (fun _ _ ne eq => ne (Fin.ext (by have h := congrArg Fin.val eq; simpa using h)))
      (List.nodup_finRange _),?_⟩
  intro x xa y yp eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp xa
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp yp
  have h := congrArg Fin.val eq
  change i.val=m+1+j.val at h
  have lim := i.isLt
  omega

theorem primary_nodup : (primaryLabels F m p D).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (active_injective eq)) ((List.nodup_finRange _).filter _)

theorem primary_sub_fringe : primaryLabels F m p D ⊆ Z.fringeLabels := by
  intro x hx
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp hx
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨y,List.mem_append_left _ ym,rfl⟩)

theorem donor_sub_outer : Z.donorLabels ⊆ Hall.without Z.fringeLabels (primaryLabels F m p D) := by
  intro x hx
  obtain ⟨y,ym,rfl⟩ := List.mem_map.mp hx
  refine Hall.mem_without.mpr ⟨List.mem_append_left _ (List.mem_map.mpr
    ⟨y,List.mem_append_right _ (List.mem_append_left _ ym),rfl⟩),?_⟩
  intro bad
  obtain ⟨z,zm,eq⟩ := List.mem_map.mp bad
  have same := active_injective eq
  exact (List.nodup_append.mp Z.active_fringe_nodup).2.2 z zm y
    (List.mem_append_left _ ym) same

theorem fringe_complement_length :
    Z.fringeLabels.length+Z.ordinaryLabels.length=m+1+p := by
  have h := Z.original_labels.length_eq
  simp only [fringeLabels,activeFringe,ordinaryLabels,List.length_append,List.length_map,List.length_finRange] at h ⊢
  omega

def paymentHeads (Q : binQuota n F m D) (x : Fin (m+1)) (skip : List (Fin (m+1+p))) :
    List (Fin (m+1+p)) :=
  (Q.outgoingHeads x).map (activeHost p)++
    Hall.without (Hall.without Z.fringeLabels (primaryLabels F m p D)) skip

theorem payment_heads_nodup (Q : binQuota n F m D) (x : Fin (m+1))
    (K : List (Fin (m+1+p))) : (Z.paymentHeads Q x K).Nodup := by
  refine List.nodup_append.mpr ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (active_injective eq))
    (Q.outgoing_heads_nodup ((Edge.graphComplete (m+1)).induce (excluded F m D)).nodup x),
    Hall.without_nodup (Hall.without_nodup Z.fringe_nodup),?_⟩
  intro u um w wm eq
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp um
  have aU := (bin_outgoing_inside D Q am).1
  have ap : activeHost p a∈primaryLabels F m p D := List.mem_map.mpr ⟨a,aU,rfl⟩
  exact (Hall.mem_without.mp (Hall.mem_without.mp wm).1).2 (eq ▸ ap)

theorem payment_heads_valid (Q : binQuota n F m D) {x : Fin (m+1)}
    (xU : x∈excluded F m D) {K : List (Fin (m+1+p))} (sub : K ⊆ Z.donorLabels)
    {y : Fin (m+1+p)} (hit : y∈Z.paymentHeads Q x K) :
    y∈Z.fringeLabels ∧ y≠activeHost p x ∧ y∉K := by
  rcases List.mem_append.mp hit with a|b
  · obtain ⟨u,um,rfl⟩ := List.mem_map.mp a
    have up := bin_outgoing_inside D Q um
    have pU : activeHost p u∈primaryLabels F m p D := List.mem_map.mpr ⟨u,up.1,rfl⟩
    exact ⟨Z.primary_sub_fringe pU,fun e => up.2 (active_injective e),
      fun bad => (Hall.mem_without.mp (Z.donor_sub_outer (sub bad))).2 pU⟩
  · obtain ⟨outer,skip⟩ := Hall.mem_without.mp b
    obtain ⟨inS,notU⟩ := Hall.mem_without.mp outer
    exact ⟨inS,fun eq => notU (eq.symm ▸ (List.mem_map.mpr ⟨x,xU,rfl⟩ :
      activeHost p x∈primaryLabels F m p D)),skip⟩

theorem payment_count (Q : binQuota n F m D) {x : Fin (m+1)}
    (xU : x∈excluded F m D) {K : List (Fin (m+1+p))}
    (nd : K.Nodup) (sub : K ⊆ Z.donorLabels) :
    Z.fringeLabels.length-1=K.length+Q.indegree x+(Z.paymentHeads Q x K).length := by
  have h := bin_outgoing_count D Q xU
  have all := Hall.length_without Z.fringe_nodup (primary_nodup (F:=F) (m:=m) (p:=p) (D:=D)) Z.primary_sub_fringe
  have k := Hall.length_without (Hall.without_nodup Z.fringe_nodup) nd
    (fun _ im => Z.donor_sub_outer (sub im))
  have countU : (primaryLabels F m p D).length=(excluded F m D).length := List.length_map _
  rw [countU] at all
  rw [paymentHeads,List.length_append,List.length_map]
  have pos : 0<(excluded F m D).length := List.length_pos_of_mem xU
  omega

theorem primary_residual (input : SortedInput F n m) (room : Room n m r δ β p d)
    (Q : binQuota n F m D) {x : Fin (m+1)} (xU : x∈excluded F m D)
    (root : (i : Fin g)→Fin (F i).order) (sites : (i : Fin g)→List (Fin (F i).order))
    (nd : ∀ i∈originalBin F m x,(sites i).Nodup)
    (away : ∀ i∈originalBin F m x,root i∉sites i)
    {K : List (Fin (m+1+p))} (kn : K.Nodup) (sub : K ⊆ Z.donorLabels)
    (exactSites : K.length=mass (originalBin F m x) (fun i => (sites i).length)) :
    mass (originalBin F m x) (fun i => (primaryUncharged (F i).graph (root i) (sites i)).length)-
      (Z.paymentHeads Q x K).length≤Z.ordinaryLabels.length := by
  have charge := primary_bin_charge x root sites nd away
  rw [←exactSites] at charge
  have cap := Q.enforces ((Edge.graphComplete (m+1)).induce (excluded F m D)).nodup x
  have eq := Z.fringe_complement_length.trans room.total
  exact primary_residual_bound n (load F m x) Z.fringeLabels.length Z.ordinaryLabels.length
    K.length (Q.indegree x) _ _ eq (input.band x).2 cap (by omega) (by omega)
    (Z.payment_count Q xU kn sub)

end Layout
end BHPT.SmallCore.Regular
