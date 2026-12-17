module
public import BHPT.SmallCoreOriginalPaidRehost
public import BHPT.SmallCoreAssistedPeelDebit

@[expose] public section

namespace BHPT.SmallCore.Assisted.PeelStar
variable {T : Tree} {x : Fin w} {heads : List (Fin w)} (S : PeelStar T x heads)

private theorem pair_unique {e f : Edge w} {x y : Fin w}
    (ax : endpoint e x) (ay : endpoint e y) (bx : endpoint f x) (bY : endpoint f y) (ne : x≠y) :
    e=f := by
  have eH := e.property
  have fH := f.property
  change e.low.val<e.high.val at eH
  change f.low.val<f.high.val at fH
  have a : (e.low=x ∧ e.high=y) ∨ (e.high=x ∧ e.low=y) := by
    unfold endpoint at ax ay; grind
  have b : (f.low=x ∧ f.high=y) ∨ (f.high=x ∧ f.low=y) := by
    unfold endpoint at bx bY; grind
  rcases a with ⟨eL,eR⟩|⟨eR,eL⟩ <;> rcases b with ⟨fL,fR⟩|⟨fR,fL⟩
  · exact Subtype.ext (Prod.ext (eL.trans fL.symm) (eR.trans fR.symm))
  · rw [eL,eR] at eH; rw [fL,fR] at fH; omega
  · rw [eL,eR] at eH; rw [fL,fR] at fH; omega
  · exact Subtype.ext (Prod.ext (eL.trans fL.symm) (eR.trans fR.symm))

theorem tip_image (u : Fin T.order) (h : u∈S.tips) : S.embed.image u∈heads :=
  Eq.mp (congrArg (fun L : List (Fin w) => S.embed.image u∈L) S.assignment)
    (List.mem_map.mpr ⟨u,h,rfl⟩)

theorem original_edges_exact (apart : x∉heads) :
    (S.embed.payment (fun _ => true)).Perm S.paid := by
  apply (List.perm_ext_iff_of_nodup (S.embed.payment_nodup _) S.distinct).mpr
  intro e
  constructor
  · intro hit
    have key : Orientation.name (e.low,e.high)∈(S.embed.payment (fun _ => true)).map Subtype.val :=
      List.mem_map.mpr ⟨e,hit,by simp [Orientation.name,Nat.le_of_lt e.property,Edge.low,Edge.high]⟩
    obtain ⟨u,um,v,vm,atU,atV,adj⟩ := S.embed.payment_contact _ key
    rcases List.mem_cons.mp um with rfl|ul
    · have vl := (List.mem_cons.mp vm).resolve_left (fun h => T.graph.adj_irrefl _ (h ▸ adj))
      have head : S.embed.image v∈heads := S.tip_image v vl
      obtain ⟨g,gm,gx,gy⟩ := S.paidHead _ head
      have ex : endpoint e x := by rw [←S.placed]; exact .inl atU
      have eq := pair_unique ex (.inr atV) gx gy (fun h => apart (h ▸ head))
      exact eq.symm ▸ gm
    · have r : v=S.root := withheld_only_parent _ _ _ _ (S.original ul) adj
      subst v
      have head : S.embed.image u∈heads := S.tip_image u ul
      obtain ⟨g,gm,gx,gy⟩ := S.paidHead _ head
      have ex : endpoint e x := by rw [←S.placed]; exact .inr atV
      have eq := pair_unique ex (.inl atU) gx gy (fun h => apart (h ▸ head))
      exact eq.symm ▸ gm
  · intro hit
    obtain ⟨ex,y,hy,ey⟩ := S.atOwner e hit
    obtain ⟨u,um,atU⟩ := List.mem_map.mp (S.assignment.symm ▸ hy)
    have source := (withheld_degree _ _ _ (S.original um)).2
    obtain ⟨g,gm,shape⟩ := source
    have rootHere : S.root∈S.root::S.tips := List.mem_cons_self
    have tipHere : u∈S.root::S.tips := List.mem_cons_of_mem _ um
    have owned : g∈PartialEmbedding.ownedSource T.graph (S.root::S.tips) (fun _ => true) := by
      apply PartialEmbedding.mem_ownedSource.mpr
      rcases shape with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨gm,a ▸ rootHere,b ▸ tipHere,rfl⟩
      · exact ⟨gm,b ▸ tipHere,a ▸ rootHere,rfl⟩
    let t : PartialEmbedding.OwnedSource T.graph (S.root::S.tips) (fun _ => true) := ⟨g,owned⟩
    have written : (S.embed.transport t)∈S.embed.payment (fun _ => true) :=
      List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩
    have forms := S.embed.transport_ends t
    have star : endpoint (S.embed.transport t) x ∧ endpoint (S.embed.transport t) y := by
      change (S.root=g.low ∧ u=g.high) ∨ (S.root=g.high ∧ u=g.low) at shape
      change ((S.embed.transport t).low=S.embed.image g.low ∧ (S.embed.transport t).high=S.embed.image g.high) ∨
        ((S.embed.transport t).high=S.embed.image g.low ∧ (S.embed.transport t).low=S.embed.image g.high) at forms
      unfold endpoint
      grind [S.placed]
    have eq := pair_unique ex ey star.1 star.2 (fun a => apart (a ▸ hy))
    exact eq.symm ▸ written

end BHPT.SmallCore.Assisted.PeelStar
