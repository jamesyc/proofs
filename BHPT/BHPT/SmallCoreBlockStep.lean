module
public import BHPT.SmallCoreBlockDual

@[expose] public section

/-! A chronological insertion updates precisely one original partial
embedding and appends the fresh packet to the one used-edge ledger.
All earlier addresses and all earlier physical payments are preserved. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs
namespace State

variable {F : Family b} (S : State F)

structure StepRecord (i : Fin b) (u : Fin (F i).order) (a : Fin b) where
  next : State F
  retains : S.Extends next
  liveHere : next.live i=u::S.live i
  liveAway : ∀ j,j≠i→next.live j=S.live j
  oldImages : ∀ j z,z∈S.live j→(next.placement j).image z=(S.placement j).image z
  newImage : (next.placement i).image u=a
  usedExact : next.used.edges=S.used.edges++newEdges a (S.predecessorNames i u)

noncomputable def nextLive (i : Fin b) (u : Fin (F i).order) (j : Fin b) : List (Fin (F j).order) :=
  if h : j=i then h.symm ▸ (u::S.live i) else S.live j

@[simp] theorem next_live_here (i : Fin b) (u : Fin (F i).order) :
    S.nextLive i u i=u::S.live i := by simp [nextLive]

theorem next_live_away (i : Fin b) (u : Fin (F i).order) (j : Fin b) (neq : j≠i) :
    S.nextLive i u j=S.live j := by simp [nextLive,neq]

noncomputable def nextPlacement (i : Fin b) (u : Fin (F i).order)
    (f : PartialEmbedding (F i).graph (Edge.graphComplete b) (u::S.live i))
    (j : Fin b) : PartialEmbedding (F j).graph (Edge.graphComplete b) (S.nextLive i u j) := by
  by_cases h : j=i
  · subst j
    exact f.relist (fun v => by rw [S.next_live_here])
  · exact (S.placement j).relist (fun v => by rw [S.next_live_away i u j h])

theorem next_image_here (i : Fin b) (u : Fin (F i).order)
    (f : PartialEmbedding (F i).graph (Edge.graphComplete b) (u::S.live i)) (v : Fin (F i).order) :
    (S.nextPlacement i u f i).image v=f.image v := by
  unfold nextPlacement
  simp [PartialEmbedding.relist]

theorem next_image_away (i : Fin b) (u : Fin (F i).order)
    (f : PartialEmbedding (F i).graph (Edge.graphComplete b) (u::S.live i))
    (j : Fin b) (neq : j≠i) (v : Fin (F j).order) :
    (S.nextPlacement i u f j).image v=(S.placement j).image v := by
  unfold nextPlacement
  simp [neq,PartialEmbedding.relist]

noncomputable def make_step (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (a : Fin b) (fresh : u∉S.live i)
    (pick : a∈S.offered i u mode base extra) : S.StepRecord i u a := by
  let avail := S.physical_extension i u mode base extra a fresh pick
  let f := Classical.choose avail
  let N : State F :=
    ⟨S.nextLive i u,(fun j => by
      by_cases h : j=i
      · subst j
        rw [S.next_live_here]
        exact List.nodup_cons.mpr ⟨fresh,S.distinct i⟩
      · rw [S.next_live_away i u j h]
        exact S.distinct j),
      S.nextPlacement i u f,
      S.addUsed (newEdges a (S.predecessorNames i u)) (new_edges_nodup _ _)
        (S.new_supply i u mode base extra a pick)⟩
  have here : N.live i=u::S.live i := S.next_live_here i u
  have away (j : Fin b) (neq : j≠i) : N.live j=S.live j := S.next_live_away i u j neq
  have images (j : Fin b) (z : Fin (F j).order) (live : z∈S.live j) :
      (N.placement j).image z=(S.placement j).image z := by
    by_cases h : j=i
    · subst j
      exact (S.next_image_here i u f z).trans ((Classical.choose_spec avail).2.1 z live)
    · exact S.next_image_away i u f j h z
  have retain : S.Extends N := by
    refine ⟨?_,fun e old => List.mem_append_left _ old⟩
    intro j x present
    obtain ⟨z,zlive,eq⟩ := List.mem_map.mp present
    have newLive : z∈N.live j := by
      by_cases h : j=i
      · subst j
        rw [here]
        exact List.mem_cons_of_mem _ zlive
      · rwa [away j h]
    exact List.mem_map.mpr ⟨z,newLive,(images j z zlive).trans eq⟩
  exact ⟨N,retain,here,away,images,(S.next_image_here i u f u).trans (Classical.choose_spec avail).1,rfl⟩

def Reserved : Prop :=
  ∀ i x y,x∈S.live i→y∈S.live i→(F i).graph.Adj x y→
    S.used.Adj ((S.placement i).image x) ((S.placement i).image y)

namespace StepRecord
variable {S} {i : Fin b} {u : Fin (F i).order} {a : Fin b} (R : S.StepRecord i u a)

theorem occupied_here : R.next.occupied i=a::S.occupied i := by
  calc
    _=(u::S.live i).map (R.next.placement i).image :=
      congrArg (List.map (R.next.placement i).image) R.liveHere
    _=_ := by
      simp only [List.map_cons,R.newImage,occupied]
      exact congrArg (List.cons a) (List.map_congr_left (fun z h => R.oldImages i z h))

theorem occupied_away (j : Fin b) (neq : j≠i) :
    R.next.occupied j=S.occupied j := by
  calc
    _=(S.live j).map (R.next.placement j).image :=
      congrArg (List.map (R.next.placement j).image) (R.liveAway j neq)
    _=_ := List.map_congr_left (fun z h => R.oldImages j z h)

theorem reservation_kept (old : S.Reserved) : R.next.Reserved := by
  intro j x y hx hy edge
  have prior (hX : x∈S.live j) (hY : y∈S.live j) :
      R.next.used.Adj ((R.next.placement j).image x) ((R.next.placement j).image y) := by
    rw [R.oldImages j x hX,R.oldImages j y hY]
    exact R.retains.adjacency (old j x y hX hY edge)
  by_cases h : j=i
  · subst j
    have freshEvent (z : Fin (F i).order) (live : z∈S.live i) (ed : (F i).graph.Adj u z) :
        R.next.used.Adj ((R.next.placement i).image u) ((R.next.placement i).image z) := by
      let y := (S.placement i).image z
      have neq : a≠y := fun e => (F i).graph.adj_ne ed
        ((R.next.placement i).injectiveOn (by rw [R.liveHere]; exact List.mem_cons_self)
          (by rw [R.liveHere]; exact List.mem_cons_of_mem _ live)
          (by rw [R.newImage,R.oldImages i z live]; exact e))
      have zmem := (S.predecessor_names_iff i u y).mpr ⟨z,live,ed,rfl⟩
      have pay := new_edge_pays a y neq _ zmem
      have joined : Edge.ofDistinct a y neq∈R.next.used.edges := by
        rw [R.usedExact]
        exact List.mem_append_right _ pay
      rw [R.newImage,R.oldImages i z live]
      refine ⟨Edge.ofDistinct a y neq,joined,?_⟩
      unfold Edge.ofDistinct
      split <;> simp [Edge.low,Edge.high,y]
    rw [R.liveHere] at hx hy
    rcases List.mem_cons.mp hx with same | xp
    · subst x
      rcases List.mem_cons.mp hy with same | yp
      · subst y
        exact False.elim ((F i).graph.adj_ne edge rfl)
      · exact freshEvent y yp edge
    · rcases List.mem_cons.mp hy with same | yp
      · subst y
        exact R.next.used.adj_symm (freshEvent x xp ((F i).graph.adj_symm edge))
      · exact prior xp yp
  · rw [R.liveAway j h] at hx hy
    exact prior hx hy

end StepRecord
end State
end BHPT.SmallCore.BlockEligibility
