module
public import BHPT.PathCMatchedLedger

@[expose] public section

/-! Execute the C.3 matched batch on the real H⁻. A fixed-site budget
also pays losses from reserving all same-guest anchors in advance. -/
namespace BHPT.PathCase.StageG.MatchedMenus
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {S : Sweep A}
  {raw : Fin m→Fin (hostOrder b)→Bool} (K : MatchedMenus S L raw)

theorem guard_room
    (i : MatchIndex S L) (z : Fin (originalLength (K.menus i).addr+1))
    (X : List (Fin (hostOrder b))) :
    (PathMenu.eligible S.remainder (K.menus i).raw z X).length ≤
      (PathMenu.eligible S.remainder (K.mask i) z X).length+(K.rowHeld (K.menus i).addr.1).length := by
  let old := PathMenu.eligible S.remainder (K.menus i).raw z X
  let bad := old.filter (fun x => decide (x∈K.rowHeld (K.menus i).addr.1))
  let good := old.filter (fun x => !decide (x∈K.rowHeld (K.menus i).addr.1))
  have nd : old.Nodup := (List.nodup_finRange _).filter _
  have a : bad.length≤(K.rowHeld (K.menus i).addr.1).length :=
    List.Nodup.length_le_of_subset (nd.filter _) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have c : good.length≤(PathMenu.eligible S.remainder (K.mask i) z X).length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro x h
    obtain ⟨has,g⟩ := List.mem_filter.mp h
    obtain ⟨free,adj⟩ := (PathMenu.mem_eligible _ _ _ _ _).mp has
    have hf : x∉K.rowHeld (K.menus i).addr.1 := fun hx => by simp [hx] at g
    exact (PathMenu.mem_eligible _ _ _ _ _).mpr ⟨Bool.and_eq_true_iff.mpr ⟨free,decide_eq_true hf⟩,adj⟩
  have together {α : Type} (W : List α) (f : α→Bool) :
      (W.filter f).length+(W.filter (fun x => !f x)).length=W.length := by
    induction W with
    | nil => rfl
    | cons a W ih => cases e : f a <;> simp_all <;> omega
  have all : bad.length+good.length=old.length := together _ _
  change old.length≤_
  omega

theorem job_input
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (base : Nat)
    (fixed : ∀ x,column (Work.plannedSites (K.jobs base)) x≤oddRadius (hostOrder b))
    (row : ∀ a,((List.finRange (S.diagonals L).length).countP (fun i => (K.menus i).addr.1==a))≤
      oddRadius (hostOrder b))
    (room : ∀ i,∀ z,∀ X : List (Fin (hostOrder b)), X.Nodup→X.length≤2→
      (∀ x∈X,x≠L.special)→40*oddRadius (hostOrder b)<
        (PathMenu.eligible S.remainder (K.menus i).raw z X).length) :
    Work.Input (K.jobs base) [L.special] (oddRadius (hostOrder b)) (oddRadius (hostOrder b))
      1 (oddRadius (hostOrder b)) (8*oddRadius (hostOrder b)) 8 := by
  let r := oddRadius (hostOrder b)
  have guards := K.job_guards base closed
  have card : (K.jobs base).length≤hostOrder b := by
    rw [K.jobs_length]
    exact Nat.le_trans (S.diag_card L) (by unfold hostOrder; omega)
  have square := oddRadius_square (hostOrder b)
  have mass : (K.jobs base).length*8<(8*r+1)*r := by
    have h : (K.jobs base).length<r*r := Nat.lt_of_le_of_lt card square
    have z := Nat.mul_lt_mul_of_pos_right h (by decide : 0<8)
    have eq : r*r*8=(8*r)*r := by ac_rfl
    rw [eq] at z
    exact Nat.lt_of_lt_of_le z (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  refine ⟨K.jobs_nodup base,guards.1,guards.2,(K.jobs_bill base).nodup_iff.mpr (S.diagEdges_nd L),
    fun x _ => fixed x,?_,?_,?_,mass,?_,?_⟩
  · intro x _
    rw [edgeIncidence_perm x (K.jobs_bill base)]
    exact S.diagEdges_cap L x
  · intro a
    unfold column Work.plannedGuests
    unfold jobs Named.residualWorks
    rw [List.map_map,List.countP_map]
    exact row a
  · intro J h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    change originalLength (K.menus i).addr+1≤8
    simp [K.length i]
  · intro J h p hp j hj adj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have e := K.away i j hj
    exact fun k => e (List.mem_singleton.mp k)
  · intro J h z nz X nd len safe
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have n := oddRadius_pos (hostOrder b)
    have high := room i z X nd len (fun x hx e => safe x hx (List.mem_singleton.mpr e))
    have bill := K.rowHeld_budget (K.menus i).addr.1 r (row _)
    have port := K.guard_room i z X
    have len7 := K.length i
    change originalLength (K.menus i).addr+1+(8*r+r*8+1)+2*(2*(r+r)+1)<
      (PathMenu.eligible S.remainder (K.mask i) z X).length
    omega

theorem execute
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false) (d : CropAddress C)
    (base : Nat) (sep : ∀ J∈S.W,J.serial<base)
    (odd : ∀ e∈A.residual.edges,e.low=L.special ∨ e.high=L.special→e∈S.edges)
    (fixed : ∀ x,column (Work.plannedSites (K.jobs base)) x≤oddRadius (hostOrder b))
    (row : ∀ a,((List.finRange (S.diagonals L).length).countP (fun i => (K.menus i).addr.1==a))≤
      oddRadius (hostOrder b))
    (room : ∀ i,∀ z,∀ X : List (Fin (hostOrder b)), X.Nodup→X.length≤2→
      (∀ x∈X,x≠L.special)→40*oddRadius (hostOrder b)<
        (PathMenu.eligible S.remainder (K.menus i).raw z X).length) :
    ∃ T : Sweep A, Live L T.remainder ∧
      T.before=S.before++(List.finRange (S.diagonals L).length).map (fun i => (K.menus i).addr) ∧
      ∃ P : List (Work.Bill (G:=S.remainder) (g:=m)),
        T.edges=S.edges++physical (Work.entries P) ∧
        T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub) ∧
        ∀ x,column (visits (Work.entries P)) x≤2*oddRadius (hostOrder b) := by
  let Q := K.binding base d
  let names := S.labels.append Q (K.binding_dom base sep) (K.binding_sep d base)
  have unchanged : ∀ J∈S.W,names.owner J=S.labels.owner J :=
    fun J h => Binding.appendOwner_left S.labels Q h
  have h := K.job_input closed base fixed row room
  obtain ⟨T,live,lab,P,edges,bills,cap⟩ := S.followMatched names unchanged (K.job_next_safe base)
    odd (K.jobs_cover base) _ _ _ _ _ _ _ h
  have key : (S.liftWorks (K.jobs base)).map names.owner =
      (List.finRange (S.diagonals L).length).map (fun i => (K.menus i).addr) := by
    unfold Sweep.liftWorks jobs Named.residualWorks
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro i hi
    have hm : (Work.lift S.remainder_sub
         ((K.menus i).residualWork S.remainder (K.stays_live i) (K.mask i) (base+i.val))) ∈
         S.liftWorks (K.jobs base) := List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩
    rw [show names.owner _ = Q.owner _ from Binding.appendOwner_right S.labels Q (K.binding_dom base sep) hm]
    exact Named.offset_lookup _ _ _ _ _ _ _
  rw [key] at lab
  refine ⟨T,live,lab,P,edges,bills,fun x => ?_⟩
  have e := cap x
  have g := fixed x
  omega

end BHPT.PathCase.StageG.MatchedMenus
