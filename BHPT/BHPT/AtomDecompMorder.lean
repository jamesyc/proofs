module
public import BHPT.AtomDecompMmarked

@[expose] public section

/-! The mark is genuinely a terminal edge in the chronological law;
there is no mark at either port, on a parent or on a free root. -/
namespace BHPT.AtomPrep.OriginalAtom.Origin
open Decomp
variable {T : Tree} {K : Nat} {A : OriginalAtom T K} (R : A.Origin)

theorem down_adj {x y} :
    A.localGraph.Adj (R.down x) (R.down y) ↔ R.sorted.localGraph.Adj x y := by
  rw [A.local_adj,R.sorted.local_adj,R.down_true,R.down_true]

theorem down_root {x : Fin R.sorted.free.length} (e : x.val+1=R.sorted.free.length) :
    R.down x=A.number R.name := by
  let y := R.sorted.number R.name
  have ty : R.sorted.free.get y=R.name :=
    R.sorted.get_number (R.same.mem_iff.mpr R.inside)
  have eq : x=y := Fin.ext (Nat.add_right_cancel (e.trans (R.origin_last ty).symm))
  exact congrArg A.number ((congrArg R.sorted.free.get eq).trans ty)

theorem mark_end (m : Fin A.free.length→Bool) (root : m (A.number R.name)=false)
    (port : ∀ p, m (A.child p)=false)
    (leaf : ∀ t, m t=true → ∃ u : Fin A.free.length, m u=false ∧
      A.localGraph.Adj t u ∧ ∀ v,A.localGraph.Adj t v→v=u)
    {x : Fin R.sorted.free.length} (hx : m (R.down x)=true) :
    x.val+1<R.sorted.free.length ∧
    (∃ p : Fin R.sorted.free.length, p.val=R.parent x.val ∧ m (R.down p)=false) ∧
    ∀ e∈R.sorted.graph.edges, e.low.val=x.val ∨ e.high.val=x.val →
      e.low.val=x.val ∧ e.high.val=R.parent x.val ∧ e.high.val<R.sorted.free.length := by
  have lt : x.val+1<R.sorted.free.length := by
    have h := x.isLt
    by_cases b : x.val+1=R.sorted.free.length
    · rw [R.down_root b,root] at hx
      contradiction
    · omega
  obtain ⟨u,h₁,_,unique⟩ := leaf _ hx
  obtain ⟨p,h,hp,hpar⟩ := R.upward x.val lt
  have eq (z) (a : R.sorted.localGraph.Adj x z) : z=p :=
    R.down_inj ((unique _ (R.down_adj.mpr a)).trans (unique _ (R.down_adj.mpr h)).symm)
  refine ⟨lt,⟨p,hpar,(congrArg m (unique _ (R.down_adj.mpr h))).trans h₁⟩,?_⟩
  intro e em hit
  have ord : e.low.val<e.high.val := e.property
  by_cases small : e.high.val<R.sorted.free.length
  · obtain ⟨a,b,adj,j,k⟩ := R.sorted.internal_ends em small
    rcases hit with t|t
    · have ax : a=x := Fin.ext (j.trans t)
      subst a
      exact ⟨t,k.symm.trans ((congrArg Fin.val (eq _ adj)).trans hpar),small⟩
    · have bx : b=x := Fin.ext (k.trans t)
      subst b
      have ap := congrArg Fin.val (eq _ (R.sorted.localGraph.adj_symm adj))
      omega
  · have z : e.high.val<R.sorted.free.length+A.fixed.length := e.high.isLt
    let i : Fin A.fixed.length := ⟨e.high.val-R.sorted.free.length,by omega⟩
    have hw : e.high.val=R.sorted.free.length+i.val := by dsimp [i]; omega
    have ea : e.low.val=x.val := by have n := x.isLt; omega
    rw [R.sorted.edge_from_port i em hw] at ea
    have p₁ : R.up (A.child i)=x := (R.up_child i).trans (Fin.ext ea)
    rw [←p₁,R.down_up,port] at hx
    contradiction

end BHPT.AtomPrep.OriginalAtom.Origin

namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase
variable {g K w l n : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder n)) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K (hostOrder n)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder n))

theorem watch_end (a x) (hx : S.watcher C high ok I a x=true) :
    let A := (S.expand C high ok).table I.label I.slotOK I.edgeOK a
    let H := (S.expand C high ok).rooted I.label I.slotOK I.edgeOK a
    x.val+1<A.free ∧
    (∃ p : Fin A.free, p.val=H.parent x.val ∧ S.watcher C high ok I a p=false) ∧
    ∀ e∈A.graph.edges, e.low.val=x.val ∨ e.high.val=x.val →
      e.low.val=x.val ∧ e.high.val=H.parent x.val ∧ e.high.val<A.free :=
  ((S.expand C high ok).origin a).mark_end
    (fun t => S.flagged C high ok ⟨a,t⟩) (S.expand_clean C high ok a)
    (S.nonport C high ok a) (S.leaf_cell C high ok a) hx

theorem watch_parent (t : Tip C) :
    let R := S.expand C high ok
    let a := S.locator C high ok t
    let f := (R.origin a.1).up
    let H := R.rooted I.label I.slotOK I.edgeOK a.1
    S.watcher C high ok I a.1 (f a.2)=true ∧
      (f (S.tip_parent C high ok t)).val=H.parent (f a.2).val := by
  let R := S.expand C high ok
  let a := S.locator C high ok t
  let o := R.origin a.1
  have mark : S.watcher C high ok I a.1 (o.up a.2)=true :=
    (R.mark_up (S.mark C high ok I) _ _).trans ((S.flags C high ok a).mpr ⟨t,rfl⟩)
  have lt := (S.watch_end C high ok I _ _ mark).1
  obtain ⟨p,adj,_,e⟩ := o.upward (o.up a.2).val lt
  have adj' : ((S.trim C high ok).body.job a.1).2.localGraph.Adj a.2 (o.down p) := by
    apply o.up_adj.mp
    rw [o.up_down]
    exact adj
  have dg : o.down p=S.tip_parent C high ok t := (S.parent_unique C high ok t _).mp adj'
  exact ⟨mark,(congrArg Fin.val ((congrArg o.up dg.symm).trans (o.up_down p))).trans e⟩

end BHPT.AtomPrep.Parity.Program
