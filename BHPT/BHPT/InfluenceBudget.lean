module
public import BHPT.WitnessInfluence
public import BHPT.Rooting

@[expose] public section

namespace BHPT.TerminalMoments

open Coins Binary
variable {v g : Nat}

def relevantEdge (y : Fin v) : Address v g→Bool
  | .inl e => decide (e.low=y ∨ e.high=y)
  | .inr _ => false

def relevantGuest (i : Fin g) : Address v g→Bool
  | .inl _ => false
  | .inr (j,_) => decide (j=i)

def relevantTip (x : Fin v) : Address v g→Bool
  | .inl _ => false
  | .inr (_,z) => decide (z=x)

def highInfluence (y : Fin v) (i : Fin g) (x : Fin v) (a : Address v g) : Bool :=
  relevantEdge y a || (relevantGuest i a || relevantTip x a)

def other (e : Edge v) (y : Fin v) : Fin v :=
  if e.low=y then e.high else e.low

theorem other_recovers (e : Edge v) (y : Fin v) (h : e.low=y ∨ e.high=y) :
    ∃ ne : y≠other e y, Edge.ofDistinct y (other e y) ne=e := by
  rcases h with e0 | e1
  · subst y
    simpa [other] using ⟨e.low_ne_high,e.canonical_low_high⟩
  · subst y
    simpa [other,e.low_ne_high] using ⟨e.low_ne_high.symm,e.canonical_high_low⟩

theorem relevantEdge_count (L : List (Address v g)) (nd : L.Nodup) (y : Fin v) :
    count L (relevantEdge y) ≤ v := by
  let K := L.filter (relevantEdge y)
  let key : Address v g→Fin v := fun a => match a with
    | .inl e => other e y
    | .inr _ => y
  have h := injective_image_le K (List.finRange v) key (nd.filter _) (fun {a b} ha hb eq => by
    have aa := (List.mem_filter.mp ha).2
    have bb := (List.mem_filter.mp hb).2
    cases a with
    | inr z => cases aa
    | inl e =>
      cases b with
      | inr z => cases bb
      | inl f =>
        change other e y=other f y at eq
        obtain ⟨ne,ee⟩ := other_recovers e y (of_decide_eq_true aa)
        obtain ⟨nf,ff⟩ := other_recovers f y (of_decide_eq_true bb)
        have same : (⟨other e y,ne⟩ : {z : Fin v // y≠z}) = ⟨other f y,nf⟩ := Subtype.ext eq
        have go := congrArg (fun z : {z : Fin v // y≠z} => Edge.ofDistinct y z.1 z.property) same
        exact congrArg Sum.inl (ee.symm.trans (go.trans ff)))
    (fun a _ => List.mem_finRange (key a))
  simpa [K,count] using h

theorem relevantGuest_count (L : List (Address v g)) (nd : L.Nodup) (i : Fin g) :
    count L (relevantGuest i) ≤ v := by
  let K := L.filter (relevantGuest i)
  -- Map the supported addresses to tips, with explicit handling of an empty host.
  by_cases v0 : v=0
  · subst v
    have none : K=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a h
      cases a with
      | inl e => exact Fin.elim0 e.low
      | inr p => exact Fin.elim0 p.2
    change K.length≤0
    rw [none]
    exact Nat.zero_le _
  · let z₀ : Fin v := ⟨0, by omega⟩
    let tip : Address v g→Fin v := fun a => match a with | .inr z => z.2 | .inl _ => z₀
    have h := injective_image_le K (List.finRange v) tip (nd.filter _)
      (fun {a b} ha hb e => by
        have ha' := (List.mem_filter.mp ha).2
        have hb' := (List.mem_filter.mp hb).2
        cases a with
        | inl z => cases ha'
        | inr a =>
          cases b with
          | inl z => cases hb'
          | inr b =>
            have aa : a.1=i := of_decide_eq_true ha'
            have bb : b.1=i := of_decide_eq_true hb'
            exact congrArg Sum.inr (Prod.ext (aa.trans bb.symm) e))
      (fun a _ => List.mem_finRange (tip a))
    simpa [K,count] using h

theorem relevantTip_count (L : List (Address v g)) (nd : L.Nodup) (x : Fin v) :
    count L (relevantTip x) ≤ g := by
  let K := L.filter (relevantTip x)
  by_cases g0 : g=0
  · subst g
    have none : K=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a h
      have hh := (List.mem_filter.mp h).2
      cases a with
      | inl e => cases hh
      | inr p => exact Fin.elim0 p.1
    change K.length≤0
    rw [none]
    exact Nat.zero_le _
  · let j₀ : Fin g := ⟨0,by omega⟩
    let guest : Address v g→Fin g := fun a => match a with | .inr z => z.1 | .inl _ => j₀
    have h := injective_image_le K (List.finRange g) guest (nd.filter _)
      (fun {a b} ha hb e => by
        have ha' := (List.mem_filter.mp ha).2
        have hb' := (List.mem_filter.mp hb).2
        cases a with
        | inl z => cases ha'
        | inr a =>
          cases b with
          | inl z => cases hb'
          | inr b =>
            have aa : a.2=x := of_decide_eq_true ha'
            have bb : b.2=x := of_decide_eq_true hb'
            exact congrArg Sum.inr (Prod.ext e (aa.trans bb.symm)))
      (fun a _ => List.mem_finRange (guest a))
    simpa [K,count] using h

theorem high_influence_count (L : List (Address v g)) (nd : L.Nodup)
    (y : Fin v) (i : Fin g) (x : Fin v) :
    count L (highInfluence y i x)≤2*v+g := by
  have e := relevantEdge_count L nd y
  have g' := relevantGuest_count L nd i
  have x' := relevantTip_count L nd x
  have h₁ := count_or_le L (relevantEdge y) (fun a => relevantGuest i a || relevantTip x a)
  have h₂ := count_or_le L (relevantGuest i) (relevantTip x)
  change count L (fun a => relevantEdge y a || (relevantGuest i a || relevantTip x a))≤2*v+g
  omega

end BHPT.TerminalMoments
