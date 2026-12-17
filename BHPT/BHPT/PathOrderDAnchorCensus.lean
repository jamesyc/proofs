module
public import BHPT.PathCaseDBoundary
public import BHPT.PathOrderDArmRows

@[expose] public section

/-! Exact census of the crop endpoints and selected indices of the actual D arms. -/
namespace BHPT.PathCase.DBook
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.SmallCore StageG Classical

variable {b j q m : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)
local notation "V" => Fin (hostOrder b)

private def rowEnds {α : Type} (f : Fin q → Bool → α) :=
  (List.finRange q).flatMap fun a => [f a false,f a true]

private theorem mem_rowEnds {α : Type} (f : Fin q → Bool → α) (x : α) :
    x∈rowEnds f ↔ ∃ a s,x=f a s := by
  simp only [rowEnds,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨a,e|e⟩
    · exact ⟨a,false,e⟩
    · exact ⟨a,true,e⟩
  · rintro ⟨a,s,e⟩
    cases s
    · exact ⟨a,.inl e⟩
    · exact ⟨a,.inr e⟩

private theorem rowEnds_nd {α : Type} (f : Fin q → Bool → α)
    (inj : ∀ {a b : Fin q×Bool}, f a.1 a.2=f b.1 b.2 → a=b) :
    (rowEnds f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => ?_,(List.nodup_finRange q).imp ?_⟩
  · have ne : f a false≠f a true := fun h =>
      Bool.noConfusion (congrArg Prod.snd (inj (a:=(a,false)) (b:=(a,true)) h))
    simpa using ne
  · intro a c ne x hx y hy e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact ne (congrArg Prod.fst (inj (a:=(a,false)) (b:=(c,false)) e))
    · exact ne (congrArg Prod.fst (inj (a:=(a,false)) (b:=(c,true)) e))
    · exact ne (congrArg Prod.fst (inj (a:=(a,true)) (b:=(c,false)) e))
    · exact ne (congrArg Prod.fst (inj (a:=(a,true)) (b:=(c,true)) e))

private theorem rowEnds_len {α : Type} (f : Fin q → Bool → α) :
    (rowEnds f).length=2*q := by
  simp [rowEnds,List.length_flatMap,DegreeLedger.sum_map_const,Nat.mul_comm]

private theorem list_row_sum {α β : Type} (S : List α) (f : α → Bool → β) (g : β→Rat) :
    ((S.flatMap fun a => [f a false,f a true]).map g).sum =
    (S.map fun a => g (f a false)+g (f a true)).sum := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Rat.add_zero,ih]

def oldAnchors (i : Fin j) : List V := rowEnds (D.old i)
def newAnchors (i : Fin j) : List V := rowEnds (D.new i)
abbrev oldMask (i : Fin j) (x : V) : Prop := x∈D.oldAnchors i
abbrev newMask (i : Fin j) (x : V) : Prop := x∈D.newAnchors i

theorem oldMask_iff (i : Fin j) (x : V) :
    D.oldMask i x ↔ ∃ a s,x=D.old i a s := mem_rowEnds _ _

theorem newMask_iff (i : Fin j) (x : V) :
    D.newMask i x ↔ ∃ a s,x=D.new i a s := mem_rowEnds _ _

theorem newAnchors_perm (i : Fin j) : (D.newAnchors i).Perm (D.pick i).all := by
  have nd : (D.newAnchors i).Nodup := rowEnds_nd _ (D.new_injective i)
  have sub : D.newAnchors i⊆(D.pick i).all := by
    intro x hx
    obtain ⟨a,s,rfl⟩ := (D.newMask_iff i x).mp hx
    exact D.new_blocked i a s
  apply (List.perm_ext_iff_of_nodup nd (D.pick i).nd).mpr
  intro x
  refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction
  intro hn
  have hsub : x::D.newAnchors i⊆(D.pick i).all := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h
    · exact sub hz
  have hc := (List.nodup_cons.mpr ⟨hn,nd⟩).length_le_of_subset hsub
  rw [List.length_cons,(D.pick i).size] at hc
  change (rowEnds (D.new i)).length+1≤2*q at hc
  rw [rowEnds_len] at hc
  omega

theorem newMask_receipt (i : Fin j) (x : V) :
    D.newMask i x ↔ x∈(D.pick i).all := (D.newAnchors_perm i).mem_iff

theorem newMask_selected_index (i : Fin j) (s : Bool) (x : Fin b) :
    D.newMask i (DPair.Projection.site L s x) ↔
      x∈(List.finRange q).map (D.pick i).pick := by
  rw [D.newMask_receipt,(D.pick i).names,DPair.Projection.pairSlot_site]

theorem masks_disjoint (i : Fin j) (x : V) (h : D.oldMask i x) (k : D.newMask i x) : False := by
  obtain ⟨a,s,rfl⟩ := (D.oldMask_iff i x).mp h
  obtain ⟨z,t,e⟩ := (D.newMask_iff i _).mp k
  exact D.old_new i a z s t e

def anchorSum (i : Fin j) (f : V→Rat) : Rat :=
  ((List.finRange q).map fun a => (f (D.old i a false)+f (D.old i a true))+
    (f (D.new i a false)+f (D.new i a true))).sum

theorem anchor_sum_lists (i : Fin j) (f : V→Rat) :
    D.anchorSum i f = ((D.oldAnchors i).map f).sum+(((D.pick i).all).map f).sum := by
  rw [←rat_sum_perm (D.newAnchors_perm i) f]
  unfold anchorSum oldAnchors newAnchors rowEnds
  rw [rat_sum_map_add,list_row_sum,list_row_sum]

private theorem point_list {α : Type} [DecidableEq α] (S : List α) (x : α) (nd : S.Nodup) :
    (S.map fun z => tally (x=z)).sum=tally (x∈S) := by
  induction S with
  | nil => simp [tally]
  | cons a S ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih tail]
    by_cases e : x=a
    · subst a
      simp [tally,no,Rat.add_zero]
    · simp [tally,e,Rat.zero_add]

theorem anchor_point_count (i : Fin j) (x : V) :
    D.anchorSum i (fun z => tally (x=z))=tally (D.oldMask i x)+tally (D.newMask i x) := by
  have nd : (D.oldAnchors i).Nodup := rowEnds_nd _ (D.old_injective i)
  rw [D.anchor_sum_lists,point_list _ _ nd,point_list _ _ (D.pick i).nd,D.newMask_receipt]

private theorem list_count_tally {α : Type} (S : List α) (p : α→Bool) :
    (S.map fun a => tally (p a=true)).sum=(S.countP p : Rat) := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.countP_cons]
    cases p a
    · simp [tally,Rat.zero_add]
    · simp [tally,Rat.natCast_add,Rat.add_comm]

/-- Exact census for any fixed row filter; the two masks need not be independent. -/
theorem anchor_masked_rows (f : Fin j → Bool) (x : V) :
    ((List.finRange j).map fun i => if f i then D.anchorSum i (fun z => tally (x=z)) else 0).sum =
    (((List.finRange j).filter fun i => f i && decide (D.oldMask i x)).length : Rat) +
    (((List.finRange j).filter fun i => f i && decide (D.newMask i x)).length : Rat) := by
  have row (i : Fin j) :
      (if f i then D.anchorSum i (fun z => tally (x=z)) else 0) =
      tally ((f i && decide (D.oldMask i x))=true)+tally ((f i && decide (D.newMask i x))=true) := by
    rw [D.anchor_point_count]
    cases f i
    · simp [tally,Rat.zero_add]
    · simp only [Bool.true_and,decide_eq_true_eq,ite_true]
  rw [List.map_congr_left (fun i _ => row i),rat_sum_map_add,list_count_tally,list_count_tally,
    List.countP_eq_length_filter,List.countP_eq_length_filter]

theorem anchor_free_rows (x y : V) :
    ((List.finRange j).map fun i => if D.free i y then D.anchorSum i (fun z => tally (x=z)) else 0).sum =
    (((List.finRange j).filter fun i => D.free i y && decide (D.oldMask i x)).length : Rat) +
    (((List.finRange j).filter fun i => D.free i y && decide (D.newMask i x)).length : Rat) :=
  D.anchor_masked_rows (fun i => D.free i y) x

theorem anchor_adjacent_count (i : Fin j) (x : V) :
    D.anchorSum i (fun z => tally (G.Adj x z)) =
    (((D.oldAnchors i).filter fun z => decide (G.Adj x z)).length : Rat) +
    ((((D.pick i).all).filter fun z => decide (G.Adj x z)).length : Rat) := by
  rw [D.anchor_sum_lists]
  simp only [←List.countP_eq_length_filter,←list_count_tally,decide_eq_true_eq]

/-- The realized paid atoms have the same census. -/
theorem paid_anchor_rows (P : PaidOrdinaryAtoms D.roster.templates) (f : Fin j→V→Rat) :
    (P.choices.map fun a =>
      let k := (keys j q).get a.1
      f k.1.1 (D.arm k).start + f k.1.1 (D.arm k).stop).sum =
    ((List.finRange j).map fun i => D.anchorSum i (f i)).sum := by
  rw [D.paid_arm_rows P (fun i x y => f i x+f i y)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  ac_rfl

end BHPT.PathCase.DBook
