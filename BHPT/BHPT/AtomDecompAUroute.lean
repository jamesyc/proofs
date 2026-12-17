module
public import BHPT.AtomDecompATskip
public import BHPT.AtomDecompAFsource

@[expose] public section

/-! A terminal parent can be named only by an original free-pin
entry or a surviving ordinary coordinate. This classification does
not involve a sample of labels. -/
namespace BHPT.AtomPrep.AtomDecomposition
open PinMerge Decomp
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (A : U.Scaffold v)

abbrev Payer (D : AtomDecomposition F K) {U : AtomDecomposition F K} (A : U.Scaffold v) :=
  ((h : A.HostHub) × Fin h.val.pins) ⊕ D.Cell

def stemID (D : AtomDecomposition F K) (u : D.LeafID) : Site F :=
  ⟨D.treeOf u,D.parentOf u⟩

noncomputable def payerSite (D : AtomDecomposition F K) {U : AtomDecomposition F K} (A : U.Scaffold v) :
    D.Payer A→Site F
  | .inl p => A.pinSite p.1 p.2
  | .inr z => D.cell z

structure Routing (D : AtomDecomposition F K) {U : AtomDecomposition F K} (A : U.Scaffold v) where
  owner : D.LeafID→D.Payer A
  actual : ∀ u,D.payerSite A (owner u)=D.stemID u

theorem parent_injective (h : D.Sound) {u t} (e : D.stemID u=D.stemID t) : u=t := by
  suffices q : ∀ x∈D.idList,∀ y∈D.idList,
      (⟨x.1,(D x.1).parent x.2⟩ : Site F)=⟨y.1,(D y.1).parent y.2⟩ → x=y from
    get_inj D.idList_distinct (q _ (List.get_mem _ _) _ (List.get_mem _ _) e)
  rintro ⟨i,x⟩ a ⟨j,y⟩ b d
  have g : i=j := congrArg Sigma.fst d
  subst j
  exact congrArg (Sigma.mk i) ((h i).parentUnique x (D.idList_mem.mp a) y
    (D.idList_mem.mp b) (eq_of_heq (Sigma.mk.inj d).2))

namespace Routing
variable {A} (H : D.Routing A)

theorem injective (h : D.Sound) {u t} (e : H.owner u=H.owner t) : u=t :=
  parent_injective h ((H.actual u).symm.trans
    ((congrArg (D.payerSite A) e).trans (H.actual t)))

theorem owner_guest (u) :
    (D.payerSite A (H.owner u)).1=D.treeOf u := by
  have e := congrArg Sigma.fst (H.actual u)
  exact e

end Routing
end BHPT.AtomPrep.AtomDecomposition

namespace BHPT.AtomPrep.Decomp.Stage
open AtomDecomposition PinMerge
variable {g v K w l N : Nat} {F : Family g} (S : Stage F K w l N) (A : S.uncut.Scaffold v)
    (C : S.Crops) (reg : S.Regular C)

include reg in
theorem paid_by (u : (S.result C).LeafID) :
    ∃ a,(S.result C).payerSite A a=(S.result C).stemID u := by
  rcases S.parent_kind C reg _ ((S.result C).chosen u) with f|k
  · obtain ⟨h,_,hm⟩ := f
    exact ⟨.inl ⟨A.hostHub (A.hubOf hm),A.pinIndex hm⟩,Scaffold.pin_site_inv A hm⟩
  obtain ⟨c,q⟩ := ((S.result C).cell_cover (S.sound C)).mpr
    (((S.sound C _).freeCover _).mp k)
  exact ⟨.inr c,q⟩

noncomputable def routing (reg : S.Regular C) : (S.result C).Routing A :=
  ⟨fun u => Classical.choose (S.paid_by A C reg u),
    fun u => Classical.choose_spec (S.paid_by A C reg u)⟩

end BHPT.AtomPrep.Decomp.Stage
