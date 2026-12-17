module
public import BHPT.PinProjectedPair
public import BHPT.BinaryLayoutAddresses

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary PinMerge
variable {v g k a : Nat}

/-- Each internal physical tag is indexed by the child in a
parent-first order. At most two additional physical tags attach
the atom to earlier, already placed anchors. -/
structure AtomTagPlan (k a : Nat) where
  parent : Fin k→Option (Fin k)
  before : ∀ x y,parent x=some y→y.val<x.val
  attachments : List (Fin a×Fin k)
  attachSmall : attachments.length≤2

def AtomTagPlan.fixedInternal (P : AtomTagPlan k a) (F : List (Fin k)) : List (Fin k) :=
  F.filter fun x => (P.parent x).any fun y => decide (y∈F)

def AtomTagPlan.fixedAttachments (P : AtomTagPlan k a) (F : List (Fin k)) :
    List (Fin a×Fin k) :=
  P.attachments.filter fun t => decide (t.2∈F)

def AtomTagPlan.fixedTagCount (P : AtomTagPlan k a) (F : List (Fin k)) : Nat :=
  F.length+(P.fixedInternal F).length+(P.fixedAttachments F).length

theorem AtomTagPlan.fixed_internal_count (P : AtomTagPlan k a) (F : List (Fin k))
    (nd : F.Nodup) (ne : F≠[]) :
    (P.fixedInternal F).length≤F.length-1 := by
  let u := F.min ne
  have uF : u∈F := List.min_mem ne
  have absent : u∉P.fixedInternal F := by
    intro h
    have t := (List.mem_filter.mp h).2
    cases q : P.parent u with
    | none => simp [q] at t
    | some y =>
      have hY : y∈F := by simpa only [q,Option.any_some,decide_eq_true_eq] using t
      have min : u≤y := List.min_le_of_mem hY
      have order := P.before u y q
      change u.val≤y.val at min
      omega
  have b : (P.fixedInternal F).length≤(F.erase u).length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro x h
    exact nd.mem_erase_iff.mpr ⟨fun e => absent (e ▸ h),(List.mem_filter.mp h).1⟩
  simpa only [List.length_erase_of_mem uF] using b

/-- No factor of the atom's total order appears in the number of
fixed tags. Zero, one, two, and three prescribed roles use at most
zero, three, six, and nine factors respectively. -/
theorem AtomTagPlan.fixed_tag_count (P : AtomTagPlan k a) (F : List (Fin k)) (nd : F.Nodup) :
    P.fixedTagCount F≤3*F.length := by
  by_cases e : F=[]
  · subst F
    simp [AtomTagPlan.fixedTagCount,AtomTagPlan.fixedInternal,AtomTagPlan.fixedAttachments]
  · have a := P.fixed_internal_count F nd e
    have b : (P.fixedAttachments F).length≤2 := Nat.le_trans (List.length_filter_le ..) P.attachSmall
    have p : 1≤F.length := by cases F <;> simp_all
    unfold AtomTagPlan.fixedTagCount
    omega

/-- Unordered coordinate addresses used by the actual hub-incidence
geometry. Physical resources and guest slots share no tag. -/
def atomPair : TerminalMoments.Address v g→Name v g×Name v g
  | .inl e => (.inl e.low,.inl e.high)
  | .inr (i,z) => (.inr i,.inl z)

theorem atom_pair_reflect {x y : TerminalMoments.Address v g}
    (e : atomPair x=atomPair y ∨ atomPair x=(atomPair y).swap) : x=y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rcases e with e|e
      · have a := Sum.inl.inj (congrArg Prod.fst e)
        have b := Sum.inl.inj (congrArg Prod.snd e)
        exact congrArg Sum.inl (Subtype.ext (Prod.ext a b))
      · have a : x.low=y.high := Sum.inl.inj (congrArg Prod.fst e)
        have b : x.high=y.low := Sum.inl.inj (congrArg Prod.snd e)
        have i := x.property
        have j := y.property
        change x.low.val<x.high.val at i
        change y.low.val<y.high.val at j
        rw [a,b] at i
        omega
    | inr y =>
      obtain ⟨i,z⟩ := y
      rcases e with e|e
      · have h := congrArg Prod.fst e
        cases h
      · have h := congrArg Prod.snd e
        cases h
  | inr x =>
    obtain ⟨i,z⟩ := x
    cases y with
    | inl y =>
      rcases e with e|e
      · have h := congrArg Prod.fst e
        cases h
      · have h := congrArg Prod.fst e
        cases h
    | inr y =>
      obtain ⟨j,t⟩ := y
      rcases e with e|e
      · have a : i=j := Sum.inr.inj (congrArg Prod.fst e)
        have b : z=t := Sum.inl.inj (congrArg Prod.snd e)
        exact congrArg Sum.inr (Prod.ext a b)
      · have h := congrArg Prod.fst e
        cases h

/-- Pairwise far literal labels force distinct atom resources to
have disjoint merge cones. This applies even when the tags share
one already fixed anchor or guest coordinate. -/
theorem actual_atom_tag_separation (Q : Name v g→Name v g→Prop) (D : Nat)
    (L : List (Name v g)) (far : ∀ x∈L,∀ y∈L,x≠y→¬Within Q D x y)
    (x y : TerminalMoments.Address v g) (xy : x≠y)
    (a : (atomPair x).1∈L) (b : (atomPair x).2∈L)
    (c : (atomPair y).1∈L) (d : (atomPair y).2∈L) :
    ¬PairWithin Q D (atomPair x) (atomPair y) := by
  intro h
  have eq (p q : Name v g) (hp : p∈L) (hq : q∈L) (h : Within Q D p q) : p=q := by
    classical
    by_cases e : p=q
    · exact e
    · exact False.elim ((far p hp q hq e) h)
  rcases h with h|h
  · exact xy (atom_pair_reflect (.inl (Prod.ext (eq _ _ a c h.1) (eq _ _ b d h.2))))
  · exact xy (atom_pair_reflect (.inr (Prod.ext (eq _ _ a d h.1) (eq _ _ b c h.2))))

end BHPT.AtomPrep
