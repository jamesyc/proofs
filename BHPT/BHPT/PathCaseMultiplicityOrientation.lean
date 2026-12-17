module
public import BHPT.PathCaseMultiplicityPhysical
public import BHPT.PathCaseMultiplicityMixedCover

@[expose] public section

namespace BHPT.PathCase.StageG
open AtomPrep AtomPrep.Parity CPanel
variable {b m k : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)} {C : Plans B}
local notation "V" => Fin (hostOrder b)

def endpointPosition (i : Fin (2*k)) : Fin k := ⟨i.val/2,by have a := i.isLt; omega⟩

def endpointSide (i : Fin (2*k)) : Bool := decide (i.val%2=1)

def endpointAt (X : List (Ticket C)) (len : X.length=k) (i : Fin (2*k)) : Tip C :=
  (X.get (Fin.cast len.symm (endpointPosition i)),endpointSide i)

theorem endpoint_at_injective {X : List (Ticket C)} (len : X.length=k) (nd : X.Nodup)
    (i j : Fin (2*k)) (e : endpointAt X len i=endpointAt X len j) : i=j := by
  have p : i.val/2=j.val/2 := by
    have q := congrArg Prod.fst e
    have u := (List.Nodup.getElem_inj nd).mp q
    exact u
  have b := congrArg Prod.snd e
  change decide (i.val%2=1)=decide (j.val%2=1) at b
  apply Fin.ext
  have h : (i.val%2=1) ↔ (j.val%2=1) := by
    constructor <;> intro h
    · exact of_decide_eq_true (b ▸ decide_eq_true h)
    · exact of_decide_eq_true (b.symm ▸ decide_eq_true h)
  omega

def endpointLabel (x y : V) (orient : List (Fin 2)) (len : orient.length=k) (i : Fin (2*k)) : V :=
  if endpointSide i ^^ decide ((dateAt orient len (endpointPosition i)).val=1) then y else x

theorem actual_oriented_word (A : Exterior C b) (x y : V) (ne : x≠y)
    (X : List (Ticket C)) (len : X.length=k)
    (hit : X.all (actualPairHit A x y)=true) :
    ∃ d∈labelTuples 2 k,∃ n : d.length=k,∀ i : Fin (2*k),
      let t := endpointAt X len i
      A.image (site C t).1 (site C t).2=endpointLabel x y d n i := by
  let t (i : Fin k) := X.get (Fin.cast len.symm i)
  let side (i : Fin k) : Fin 2 := if startAt A (t i)=x then 0 else 1
  let O := List.ofFn side
  have z : O.length=k := List.length_ofFn
  have inside : O∈labelTuples 2 k := z ▸ label_tuple_complete O
  have eq (i : Fin k) : dateAt O z i=side i := by
    rw [dateAt,List.get_eq_getElem]
    simp only [O,List.getElem_ofFn]
    exact congrArg side (Fin.ext rfl)
  refine ⟨O,inside,z,?_⟩
  intro i
  let a := t (endpointPosition i)
  have ha : a∈X := List.get_mem ..
  have ori := actual_pair_orientation A x y ne a (List.all_eq_true.mp hit a ha)
  change A.image (site C (a,endpointSide i)).1 (site C (a,endpointSide i)).2=_
  unfold endpointLabel
  rw [eq]
  change A.image (site C (a,endpointSide i)).1 (site C (a,endpointSide i)).2 =
    (if endpointSide i ^^ decide ((if startAt A a=x then (0:Fin 2) else 1).val=1) then y else x)
  rcases ori with h|h
  · rw [h.1,ite_eq_left rfl]
    cases e : endpointSide i
    · exact h.1
    · exact h.2
  · rw [h.1,ite_eq_right ne.symm]
    cases e : endpointSide i
    · exact h.1
    · exact h.2

end BHPT.PathCase.StageG

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary PathCase Decomp StageG
variable {g K w l v b k : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed v)

include I in
theorem every_chart_atom_distinct (X : List (Ticket C)) (len : X.length=k) (nd : X.Nodup)
    (guests : ∀ a∈X,∀ d∈X,a.1=d.1→a=d)
    (i j : Fin (2*k)) (eq : (S.locator C high ok (endpointAt X len i)).1=
      (S.locator C high ok (endpointAt X len j)).1) : i=j := by
  let a := endpointAt X len i
  let d := endpointAt X len j
  have ha := S.tip_guest C high ok I a
  have hd := S.tip_guest C high ok I d
  rw [show (S.locator C high ok a).1=(S.locator C high ok d).1 from eq] at ha
  have row := ha.symm.trans hd
  have aX : a.1∈X := List.get_mem ..
  have dX : d.1∈X := List.get_mem ..
  have ad : a.1=d.1 := guests a.1 aX d.1 dX row
  apply endpoint_at_injective len nd i j
  change a=d
  change (S.locator C high ok a).1=(S.locator C high ok d).1 at eq
  rcases a with ⟨a,c⟩
  rcases d with ⟨d,f⟩
  change a=d at ad
  subst d
  cases c <;> cases f
  · rfl
  · exact False.elim (S.split_jobs C high ok a eq)
  · exact False.elim (S.split_jobs C high ok a eq.symm)
  · rfl

end BHPT.AtomPrep.Parity.Program
