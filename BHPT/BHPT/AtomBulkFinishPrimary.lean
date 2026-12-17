module
public import BHPT.AtomBulkFinishDouble

@[expose] public section

/-! # The ordinary primary multiplier

This is the exact, pre-averaging right side of (D).  An internal
edge has at most one primary factor even if both of its endpoints
are prescribed. A genuine secondary role is excluded, not silently
assigned an ordinary tag.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern
variable {v g c : Nat} {S : AtomTemplate v g}

namespace RootedBulk

variable (R : RootedBulk S)

def Special (x : Nat) : Prop :=
  ∃ e∈S.graph.edges, S.free≤e.high.val ∧ e.low.val=x ∧ e.high.val≠S.free+R.primary

def primaryIndex (a : 0<S.fixed) : Fin S.fixed := ⟨R.primary,R.index a⟩

noncomputable def firstEdge (a : 0<S.fixed) : LocalEdge S :=
  Classical.choose (R.attachment (R.primaryIndex a))

theorem first_ok (a : 0<S.fixed) :
    R.firstEdge a∈S.graph.edges ∧ (R.firstEdge a).high.val=S.free+R.primary ∧
    ∀ f∈S.graph.edges, f.high.val=S.free+R.primary→f=R.firstEdge a :=
  Classical.choose_spec (R.attachment (R.primaryIndex a))

theorem primary_only {x : Nat} (regular : ¬R.Special x)
    {e : LocalEdge S} (m : e∈S.graph.edges) (fixed : ¬e.high.val<S.free)
    (lo : e.low.val=x) :
    e.high.val=S.free+R.primary ∧ x+1=S.free ∧ 0<S.fixed := by
  have h : e.high.val=S.free+R.primary := Classical.byContradiction fun n =>
    regular ⟨e,m,Nat.le_of_not_lt fixed,lo,n⟩
  have l := e.high.isLt
  have root := R.root e m h
  exact ⟨h,by omega,by omega⟩

theorem special_unique (two : S.fixed≤2) {x y : Nat}
    (p : R.Special x) (q : R.Special y) : x=y := by
  obtain ⟨e,me,he,le,ne⟩ := p
  obtain ⟨f,mf,hf,lf,nf⟩ := q
  have ee := e.high.isLt
  have ff := f.high.isLt
  have i := R.index (by omega)
  let j := fixedEnd S e (Nat.not_lt_of_ge he)
  obtain ⟨b,_,_,eq⟩ := R.attachment j
  have h : j.val=e.high.val-S.free := rfl
  have a := eq e me (by omega)
  have d := eq f mf (by omega)
  have : e=f := a.trans d.symm
  exact le.symm.trans ((congrArg (fun u => (Edge.low u).val) this).trans lf)

end RootedBulk

namespace PinMerge.BulkMenu
variable {P : BulkPaint v g c} (st : BulkStatus v g) (σ : BulkTape v g c)
  (J : BulkMenu S P) (R : RootedBulk S)

noncomputable def primaryFactor (x : Nat) (y : Fin v) : Rat :=
  if a : 0<S.fixed then
    if x+1=S.free then
      edgeFactor P st σ (J.edge (R.firstEdge a)) y (S.anchor (R.primaryIndex a))
    else 1
  else 1

theorem ordinary_incidence (x : Nat) (y : Fin v) (regular : ¬R.Special x) :
    J.incidentCost st σ x y=J.primaryFactor st σ R x y := by
  have singlePrice {e : LocalEdge S} (m : e∈S.graph.edges)
      (other : 0<S.fixed→x+1=S.free→e.high.val=S.free+R.primary→False) :
      J.attachAt st σ x y e=1 := by
    unfold attachAt
    split
    · rfl
    · rename_i h
      split
      · rename_i l
        obtain ⟨q,s,k⟩ := R.primary_only regular m h l
        exact False.elim (other k s q)
      · rfl
  unfold incidentCost primaryFactor
  by_cases a : 0<S.fixed
  · rw [dite_eq_left a]
    by_cases first : x+1=S.free
    · rw [ite_eq_left first]
      obtain ⟨m,h,b⟩ := R.first_ok a
      rw [bulk_product_at S.graph.nodup m]
      · have u : ¬(R.firstEdge a).high.val<S.free := by omega
        have l := R.root _ m h
        have eq : fixedEnd S (R.firstEdge a) u=R.primaryIndex a := Fin.ext
          (show (R.firstEdge a).high.val-S.free=R.primary by omega)
        rw [attachAt,dite_eq_right u,ite_eq_left (show (R.firstEdge a).low.val=x by omega),eq]
      · exact fun t w n => singlePrice w (fun _ _ q => n (b t w q))
    · rw [ite_eq_right first]
      exact prod_map_one _ fun _ m => singlePrice m fun _ s _ => first s
  · rw [dite_eq_right a]
    exact prod_map_one _ fun _ m => singlePrice m fun k _ _ => a k

theorem ordinary_toll (x : Fin S.free) (y : Fin v) (regular : ¬R.Special x.val) :
    J.toll st σ (single S.free x.val y) =
      slotFactor P st σ (J.slot x) S.guest y * J.primaryFactor st σ R x.val y := by
  rw [J.single_toll st σ x y,J.ordinary_incidence st σ R _ _ regular]

theorem internal_toll (t : LocalEdge S) (m : t∈S.graph.edges)
    (inside : t.high.val<S.free) (y z : Fin v)
    (fst : ¬R.Special t.low.val) (snd : ¬R.Special t.high.val) :
    J.toll st σ (double S.free t.low.val t.high.val y z) =
      edgeFactor P st σ (J.edge t) y z *
      (slotFactor P st σ (J.slot ⟨t.low.val,edge_free J.incident t m⟩) S.guest y *
      (slotFactor P st σ (J.slot ⟨t.high.val,inside⟩) S.guest z *
        J.primaryFactor st σ R t.high.val z)) := by
  have ne : t.low.val+1≠S.free := by have a : t.low.val<t.high.val := t.property;omega
  rw [J.double_toll st σ _ m inside,
    J.ordinary_toll st σ R ⟨t.low.val,edge_free J.incident t m⟩ _ fst,
    J.ordinary_toll st σ R ⟨t.high.val,inside⟩ _ snd]
  have ok : J.primaryFactor st σ R t.low.val y=1 := by
    unfold primaryFactor
    by_cases a : 0<S.fixed
    · rw [dite_eq_left a,ite_eq_right ne]
    · rw [dite_eq_right a]
  rw [ok,Rat.mul_one]

end PinMerge.BulkMenu
end BHPT.AtomPrep
