module
public import BHPT.SmallCoreDonorLiveLists

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted SafePairs MultiLeaf SampleFactorial.Tickets BlockEligibility
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem donor_addr_pairwise {i j : Fin Z.chosen.donors.length} {x y : Fin (width n R)}
    (eq : (Z.donorLoc i).toFun x=(Z.donorLoc j).toFun y) : i=j := by
  have all := Z.original_labels.nodup_iff.mpr (List.nodup_finRange _)
  have together : (Z.chosen.donors.flatten++Z.chosen.regular.flatten).Nodup :=
    (List.nodup_append.mp ((List.nodup_append.mp all).2.1)).1
  have nd := (List.nodup_append.mp together).1
  have ident : (Z.donorBlock i).get (Fin.cast (Z.donorRow i).len.symm x)=
      (Z.donorBlock j).get (Fin.cast (Z.donorRow j).len.symm y) :=
    Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) eq)
  exact layer_index nd (u:=List.get_mem _ (Fin.cast (Z.donorRow i).len.symm x))
    (ident.symm ▸ List.get_mem _ (Fin.cast (Z.donorRow j).len.symm y))

variable {E : List (Edge (m+1+p))} {Rheads : List (Fin (m+1+p))}

abbrev NativeDonorBill (i : Fin Z.chosen.donors.length) (A : Z.DonorPanel i) :=
  A.globalResidual.LeafBill (debitForest (Edge.graphComplete (m+1+p)) E) (A.liveAllowed E Rheads)

theorem donor_native_disjoint {i j : Fin Z.chosen.donors.length} (ne : i≠j)
    {A : Z.DonorPanel i} {B : Z.DonorPanel j}
    (aLoc : A.loc=Z.donorLoc i) (bLoc : B.loc=Z.donorLoc j)
    (apart : ∀ y∈Rheads,y∉Z.fringeLabels)
    (a : Z.NativeDonorBill (E:=E) (Rheads:=Rheads) i A)
    (b : Z.NativeDonorBill (E:=E) (Rheads:=Rheads) j B) :
    ∀ e∈a.spent,∀ f∈b.spent,e≠f := by
  intro e em f fm hit
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp em
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp fm
  have aTail : A.globalResidual.right u∈Z.donorLabels := Z.donor_loc_iff.mpr ⟨i,_,by
    change (Z.donorLoc i).toFun _=A.loc.toFun _
    rw [aLoc]⟩
  have bTail : B.globalResidual.right v∈Z.donorLabels := Z.donor_loc_iff.mpr ⟨j,_,by
    change (Z.donorLoc j).toFun _=B.loc.toFun _
    rw [bLoc]⟩
  have h : Orientation.name (A.globalResidual.right u,a.head u)=
      Orientation.name (B.globalResidual.right v,b.head v) :=
    (Leaf.name_ofDistinct _).symm.trans ((congrArg Subtype.val hit).trans (Leaf.name_ofDistinct _))
  rcases Leaf.sorted_name_inj h with straight|cross
  · apply ne
    apply Z.donor_addr_pairwise
    simpa only [Panel.globalResidual,aLoc,bLoc] using straight.1
  · exact apart _ (Hall.mem_without.mp (b.legal v)).1
      (cross.1 ▸ (Hall.mem_without.mp (Z.donor_sub_outer aTail)).1)

theorem donor_batch_settle (nd : E.Nodup)
    (A : ∀ i,Z.DonorPanel i) (aLoc : ∀ i,(A i).loc=Z.donorLoc i)
    (aHeads : ∀ i,(A i).heads=Z.fringeLabels)
    (RND : Rheads.Nodup) (apart : ∀ y∈Rheads,y∉Z.fringeLabels)
    (k : Fin Z.chosen.donors.length→Nat)
    (fits : ∀ i,exactMean (BlockClass.originalBlock G (Z.donorBlock i) (Z.donorRow i).len)+
        δ*exactMean (BlockClass.originalBlock G (Z.donorBlock i) (Z.donorRow i).len)≤(k i:Rat))
    (rates : ∀ i a,k i+(targetsInto E Rheads ((Z.donorLoc i).toFun a)).length≤Rheads.length) :
    ∃ C : ∀ i,Z.NativeDonorBill (E:=E) (Rheads:=Rheads) i (A i),
      ∃ T : ∀ i,(A i).TerminalHeads,
        (∀ i,((A i).terminalRows (T i)).map (receiptName (A i).globalFrames)=(C i).spent.map Subtype.val) ∧
        let added := (List.finRange Z.chosen.donors.length).flatMap (fun i => (C i).spent)
        (E++added).Nodup ∧
        (∀ e∈added,e.low∈Z.fringeLabels ∨ e.high∈Z.fringeLabels) := by
  have pay (i : Fin Z.chosen.donors.length) := (A i).pay_from_measured_crossings E nd Z.fringeLabels
    Rheads RND apart (fun x => (Hall.mem_without.mp (Z.donor_sub_outer
      (Z.donor_loc_iff.mpr ⟨i,x,by rw [aLoc i]⟩))).1)
    (fun _ h => aHeads i ▸ h) (k i) (fits i) (fun a => by rw [aLoc i]; exact rates i a)
  classical
  let C (i) := Classical.choose (pay i)
  let T (i) := Classical.choose (Classical.choose_spec (pay i))
  have Tspec (i : Fin Z.chosen.donors.length) := Classical.choose_spec (Classical.choose_spec (pay i))
  let added := (List.finRange Z.chosen.donors.length).flatMap (fun i => (C i).spent)
  have newND : added.Nodup := by
    unfold added
    rw [List.flatMap_def]
    apply List.pairwise_flatten.mpr
    refine ⟨?_,List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_)⟩
    · intro L LM
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp LM
      exact (C i).spent_nodup
    · intro i j ne
      exact Z.donor_native_disjoint ne (aLoc i) (aLoc j) apart (C i) (C j)
  have each (e : Edge (m+1+p)) (h : e∈added) : e∉E ∧ (e.low∈Z.fringeLabels ∨ e.high∈Z.fringeLabels) := by
    obtain ⟨i,_,em⟩ := List.mem_flatMap.mp h
    exact (Tspec i).2.1 e em
  refine ⟨C,T,fun i => (Tspec i).2.2,?_,fun e em => (each e em).2⟩
  exact List.nodup_append.mpr ⟨nd,newND,fun e em f fm eq => (each f fm).1 (eq ▸ em)⟩

/-- Late leaves on either side of the fringe use no edge between two
regular locations. This is the concrete support needed by the
terminal affine-choice and damage-degree replay. -/
theorem no_regular_cross_from_fringe (L : List (Edge (m+1+p)))
    (support : ∀ e∈L,e.low∈Z.fringeLabels ∨ e.high∈Z.fringeLabels) :
    ∀ e∈L,∀ i j x y,(Z.regLoc i).toFun x=e.low→(Z.regLoc j).toFun y=e.high→i=j := by
  intro e em i j x y low high
  exact False.elim ((support e em).elim
    (fun p => Z.reg_addr_fringe i x (low.symm ▸ p))
    (fun p => Z.reg_addr_fringe j y (high.symm ▸ p)))

end BHPT.SmallCore.Regular.Layout
