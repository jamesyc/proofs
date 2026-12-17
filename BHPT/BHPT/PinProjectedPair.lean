module
public import BHPT.PinHostCodes
public import BHPT.PinDyadicReads

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins
variable {l r m v g : Nat} {α : Type}

theorem walk_reverse_length {R : α→α→Prop} (sym : ∀ {x y},R x y→R y x)
    {x y : α} {L : List α} (p : Trajectory R x y L) :
    ∃ A,Trajectory R y x A ∧ A.length=L.length := by
  induction L generalizing x with
  | nil =>
    have h : x=y := p
    exact ⟨[],h.symm,rfl⟩
  | cons z L ih =>
    obtain ⟨A,q,len⟩ := ih p.2
    exact ⟨A++[x],walk_join q ⟨sym p.1,rfl⟩,by simp only [List.length_append,List.length_cons,List.length_nil,len]⟩

theorem radius_reverse {R : α→α→Prop} (sym : ∀ {x y},R x y→R y x) {d : Nat} {x y : α}
    (a : Within R d x y) : Within R d y x := by
  obtain ⟨L,p,n⟩ := a
  obtain ⟨A,q,e⟩ := walk_reverse_length sym p
  exact ⟨A,q,e.symm ▸ n⟩

theorem pair_reverse {R : α→α→Prop} (sym : ∀ {x y},R x y→R y x) {d : Nat} {x y : α×α}
    (a : PairWithin R d x y) : PairWithin R d y x :=
  a.elim (fun p => .inl ⟨radius_reverse sym p.1,radius_reverse sym p.2⟩)
    (fun p => .inr ⟨radius_reverse sym p.2,radius_reverse sym p.1⟩)

/-- Independent copy selection includes all layers, even though
realized color configurations in each layer are not themselves
independent. This is the geometric form with both possible pairings
of the physical names explicitly excluded. -/
theorem projected_plan_pair {lines : Fin m→PinColor.Line l r} (Q : PinProjection lines v g)
    {n : Nat} {scope : Fin m→Bool} (P : DyadicPlan lines n scope) (s : Rat) (d : Nat) (x y : Fin m)
    (far : ¬PairWithin Q.incidence (4*(n*(d+1))) (Q.token x).pair (Q.token y).pair) :
    expectation (planProb s) (planAddresses m n) (fun w => underPlan P d x w*underPlan P d y w)=
      pinPresence P s d x*pinPresence P s d y := by
  apply plan_selection_pair
  intro z xz yz
  have path := pair_join (Q.read_cone xz) (pair_reverse Q.symmetric (Q.read_cone yz))
  have len : 2*(n*(d+1))+2*(n*(d+1))=4*(n*(d+1)) := by omega
  exact far (len ▸ path)

end BHPT.AtomPrep.PinMerge
