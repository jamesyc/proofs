module
public import BHPT.PathCLaunchSupply

@[expose] public section

/-! Count surviving original crop IDs through the exact append of a
matched-seven payment to the odd-host payment. Short and long
quotas are not additional sample events. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Nibble Engine CPrecharge
variable {b m j q g : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}
local notation "V" => Fin (hostOrder b)

noncomputable def paidRow (S : Sweep I) (i : Fin m) : List (Fin ((C i).count)) := by
  classical
  exact (List.finRange ((C i).count)).filter
    (fun a=>decide ((⟨i,a⟩ : CropAddress C)∈S.before))

theorem paidRow_column (S : Sweep I) (i : Fin m) :
    (paidRow S i).length=column (S.before.map Sigma.fst) i := by
  classical
  let X : List (CropAddress C) := (paidRow S i).map (fun a=>⟨i,a⟩)
  let Y := S.before.filter (fun a=>a.1==i)
  have xnd : X.Nodup := by
    apply List.Pairwise.map _ _ ((List.nodup_finRange _).filter _)
    intro a c ne e
    have h : a=c := by injection e
    exact ne h
  have ynd : Y.Nodup := (SweepRoutes.Sweep.before_nd S).filter _
  have perm : X.Perm Y := by
    apply (List.perm_ext_iff_of_nodup xnd ynd).mpr
    intro a
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hk).2,beq_self_eq_true _⟩
    · intro h
      -- Work with the actual address a, keeping its dependent slot.
      obtain ⟨d,w⟩ := a
      have e : d=i := beq_iff_eq.mp (List.mem_filter.mp h).2
      subst d
      exact List.mem_map.mpr ⟨w,List.mem_filter.mpr
        ⟨List.mem_finRange _,decide_eq_true (List.mem_filter.mp h).1⟩,rfl⟩
  rw [column,List.countP_map,List.countP_eq_length_filter]
  simpa only [X,Y,List.length_map,Function.comp_def]
    using perm.length_eq

theorem paid_unpaid_row (S : Sweep I) (i : Fin m) :
    (unpaidRow S i).length + column (S.before.map Sigma.fst) i = (C i).count := by
  classical
  rw [←paidRow_column]
  let Q := List.finRange ((C i).count)
  have eq (Q : List (Fin ((C i).count))) :
      (Q.filter (fun a=>decide ((⟨i,a⟩ : CropAddress C)∉S.before))).length+
      (Q.filter (fun a=>decide ((⟨i,a⟩ : CropAddress C)∈S.before))).length=Q.length := by
    induction Q with
    | nil => rfl
    | cons a Q ih =>
      by_cases h : (⟨i,a⟩ : CropAddress C)∈S.before <;>
        simp [h] at * <;> omega
  have h := eq Q
  dsimp only [Q] at h
  simpa only [paidRow,unpaidRow,List.length_finRange] using h

theorem paid_column_unchanged (i : Fin m) {X : List (CropAddress C)}
    (before : T.before=S.before++X) (out : ∀ a∈X,a.1≠i) :
    column (T.before.map Sigma.fst) i=column (S.before.map Sigma.fst) i := by
  rw [before,List.map_append,column,List.countP_append]
  have zero : (X.map Sigma.fst).countP (fun x=>x==i)=0 := by
    rw [List.countP_eq_zero]
    intro x h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact fun e=>out _ ha (beq_iff_eq.mp e)
  rw [zero,Nat.add_zero]
  rfl

private theorem map_get {α : Type} (X : List α) :
    ((List.finRange X.length).map X.get)=X := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp

theorem long_owner_count (S : Sweep I) (owner : Fin g→Fin m) (i : Fin g)
    (inj : ∀ {a c},owner a=owner c→a=c)
    (eleven : ∀ a : Fin ((C (owner i)).count),lengthAt (⟨owner i,a⟩ : CropAddress C)=11) :
    ((List.finRange (unpaidLong S owner).length).filter (fun k=>longOwner S owner k==i)).length =
      (unpaidRow S (owner i)).length := by
  classical
  let A := unpaidLong S owner
  let X := (List.finRange A.length).filter (fun k=>longOwner S owner k==i)
  let Y : List (CropAddress C) := (unpaidRow S (owner i)).map (fun a=>⟨owner i,a⟩)
  have xnd : (X.map A.get).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq=>ne (Fin.ext ((List.Nodup.getElem_inj ((unpaid_nd S).filter _)).mp eq)))
      ((List.nodup_finRange _).filter _)
  have ynd : Y.Nodup := by
    apply List.Pairwise.map _ _ ((List.nodup_finRange _).filter _)
    intro a c ne e
    have h : a=c := by injection e
    exact ne h
  have p : (X.map A.get).Perm Y := by
    apply (List.perm_ext_iff_of_nodup xnd ynd).mpr
    intro a
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      have e : longOwner S owner k=i := beq_iff_eq.mp (List.mem_filter.mp hk).2
      have named := (longOwner_named S owner k).symm.trans (congrArg owner e)
      have unpaid : A.get k∉S.before :=
        (mem_unpaid S _).mp (List.mem_filter.mp (show A.get k∈unpaidLong S owner from List.get_mem A k)).1
      generalize av : A.get k = a at named unpaid ⊢
      obtain ⟨u,v⟩ := a
      change u=owner i at named
      subst u
      exact List.mem_map.mpr ⟨v,(mem_unpaid_row S _ _).mpr unpaid,rfl⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      let a : CropAddress C := ⟨owner i,v⟩
      have hx : a∈A := by
        apply List.mem_filter.mpr
        refine ⟨(mem_unpaid S _).mpr ((mem_unpaid_row S _ _).mp hv),?_⟩
        simp [namedJ1,a,eleven v]
      obtain ⟨k,eq⟩ := List.mem_iff_get.mp hx
      refine List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,eq⟩
      apply beq_iff_eq.mpr
      apply inj
      exact (longOwner_named S owner k).trans (congrArg Sigma.fst eq)
  simpa only [X,Y,A,List.length_map] using p.length_eq

theorem stageC_short_sizes {dOwner : Fin j→Fin m}
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (offD : ∀ a∈X,∀ i,dOwner i≠a.1)
    (initial : ∀ i,(C (dOwner i)).count=q+1)
    (once : ∀ i,column (S.before.map Sigma.fst) (dOwner i)=1) :
    ∀ i,(unpaidRow T (dOwner i)).length=q := by
  intro i
  have h := paid_unpaid_row T (dOwner i)
  rw [paid_column_unchanged _ before (fun a ha e=>offD a ha i e.symm),once] at h
  have a := h.trans (initial i)
  omega

theorem stageC_long_sizes {fOwner : Fin g→Fin m}
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (offF : ∀ a∈X,∀ i,fOwner i≠a.1)
    (initial : ∀ i,(C (fOwner i)).count=g) (g2 : 2≤g)
    (eleven : ∀ i a,lengthAt (⟨fOwner i,a⟩ : CropAddress C)=11)
    (inj : ∀ {a c},fOwner a=fOwner c→a=c)
    (once : ∀ i,column (S.before.map Sigma.fst) (fOwner i)≤1) :
    (∀ a,((List.finRange (unpaidLong T fOwner).length).filter
      (fun i=>longOwner T fOwner i==a)).length≤g) ∧
    (∀ a,g≤2*((List.finRange (unpaidLong T fOwner).length).filter
      (fun i=>longOwner T fOwner i==a)).length) := by
  have h (i : Fin g) := paid_unpaid_row T (fOwner i)
  have k (i : Fin g) := once i
  have bound (i : Fin g) :
      let c := ((List.finRange (unpaidLong T fOwner).length).filter
        (fun x=>longOwner T fOwner x==i)).length
      c≤g ∧ g≤2*c := by
    dsimp only
    rw [long_owner_count T fOwner i @inj (eleven i)]
    have p := h i
    have v := k i
    rw [paid_column_unchanged _ before (fun a ha e=>offF a ha i e.symm)] at p
    have a := p.trans (initial i)
    omega
  exact ⟨fun i=>(bound i).1,fun i=>(bound i).2⟩

end BHPT.PathCase.StageG.CPanel
