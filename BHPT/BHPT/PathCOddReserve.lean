module
public import BHPT.PathCOddShapes
public import BHPT.PathCaseCPreassign

@[expose] public section

/-! One immutable original crop per passing or untouched J₀ guest.
The catalogue is indexed by selected guests, not by all rows of the
same family; the Hall names and inherited endpoint debit remain literal. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m r q : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} (A : Exterior C b)

/-- Only eligible original vacancies are catalogued: for example, no
previously prescribed crop and no crop anchored at the odd host. -/
structure OddReserve (A : Exterior C b) (L : SideLayout b) (r q : Nat) where
  guest : Fin r → Fin m
  injective : ∀ {a c},guest a=guest c→a=c
  crop : (i : Fin r) → Fin q → Fin (C (guest i)).count
  distinct : ∀ i {a c},crop i a=crop i c→a=c
  away : ∀ i j,let a : CropAddress C := ⟨guest i,crop i j⟩
    startAt A a≠L.special ∧ stopAt A a≠L.special

namespace OddReserve
variable {A} (R : OddReserve A L r q)

def address (i : Fin r) (k : Fin q) : CropAddress C := ⟨R.guest i,R.crop i k⟩

def ends (i : Fin r) (k : Fin q) := endsAt A (R.address i k)

theorem leftInj (i : Fin r) {k j : Fin q} (h : (R.ends i k).1=(R.ends i j).1) :
    k=j := by
  change OddActual.image A (R.guest i) (R.crop i k,false)=
    OddActual.image A (R.guest i) (R.crop i j,false) at h
  exact R.distinct i (congrArg Prod.fst (OddActual.image_inj A _ h))

theorem rightInj (i : Fin r) {k j : Fin q} (h : (R.ends i k).2=(R.ends i j).2) :
    k=j := by
  change OddActual.image A (R.guest i) (R.crop i k,true)=
    OddActual.image A (R.guest i) (R.crop i j,true) at h
  exact R.distinct i (congrArg Prod.fst (OddActual.image_inj A _ h))

theorem sidesApart (i : Fin r) (k : Fin q) : (R.ends i k).1≠(R.ends i k).2 := by
  intro h
  change OddActual.image A (R.guest i) (R.crop i k,false)=
    OddActual.image A (R.guest i) (R.crop i k,true) at h
  exact Bool.noConfusion (congrArg Prod.snd (OddActual.image_inj A _ h))

def debit (f : Fin r → Fin q) : List (Fin (hostOrder b)) :=
  CPrecharge.charges R.ends ((List.finRange r).map fun i => (i,f i))

/-- Advance the actual host-endpoint cap, not an average per guest.
The selected IDs inject into the original crop inventory. -/
theorem choose (initial : List (Fin (hostOrder b))) (cap hot : Nat)
    (wide : 1+2*hot<q)
    (mass : initial.length+2*r<(hot+1)*cap)
    (bounded : ∀ x,column initial x≤cap) :
    ∃ f : Fin r→Fin q,
      (∀ {i j},R.address i (f i)=R.address j (f j)→i=j) ∧
      ∀ x,column (initial++R.debit f) x≤cap := by
  obtain ⟨P,nd,perm,paid⟩ := reserve_crops R.ends (List.finRange r) initial cap hot 1
    (DHall.column_one (List.nodup_finRange _)) wide (by simpa using mass) bounded
    R.leftInj R.rightInj R.sidesApart
  have hits (i : Fin r) : ∃ k,(i,k)∈P := by
    obtain ⟨⟨j,k⟩,h,e⟩ := List.mem_map.mp (perm.symm.subset (List.mem_finRange i))
    change j=i at e
    subst j
    exact ⟨k,h⟩
  classical
  let f (i : Fin r) := Classical.choose (hits i)
  have hf (i) : (i,f i)∈P := Classical.choose_spec (hits i)
  let Q := (List.finRange r).map fun i => (i,f i)
  have qnd : Q.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun n e => n (congrArg Prod.fst e)))
  have sub : Q⊆P := by
    intro z h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hf i
  have len : Q.length=P.length := by simpa [Q] using perm.length_eq.symm
  have qp : Q.Perm P := by
    apply (List.perm_ext_iff_of_nodup qnd nd).mpr
    exact fun z => ⟨fun h => sub h,fun h => by
      have kept := Hall.perm_without nd qnd sub
      have money := kept.length_eq
      rw [List.length_append,len] at money
      have hnil : Hall.without P Q=[] :=
        List.length_eq_zero_iff.mp (by omega)
      exact (List.mem_append.mp (kept.symm.subset h)).resolve_right (by simp [hnil])⟩
  refine ⟨f,fun e => R.injective (congrArg Sigma.fst e),?_⟩
  intro x
  have p := (List.Perm.flatMap_right (fun a : Fin r×Fin q =>
    [(R.ends a.1 a.2).1,(R.ends a.1 a.2).2]) qp).append_left initial
  exact Nat.le_trans (Nat.le_of_eq (p.countP_eq (· == x))) (paid x)

end OddReserve
end BHPT.PathCase.StageG
