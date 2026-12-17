module
public import BHPT.PathDProbeChoose

@[expose] public section

/-! Realize the single trimmed table as a DBook. The original dispatch,
if any, carries no information: it will be reassigned by the Hall step. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

open DPair

def eligible (i : Fin j) := L.eligible (D.before i)

def table (a : DPair.Address j b) := task D.pending a.1 a.2

def replacePick (P : ∀ i,L.DIndexReceipt (D.before i) q) : DBook I L G j q :=
  { D with pick := P }

theorem selected_iff (i : Fin j) (s : Bool) (x : Fin b) :
    table D (i,x)=true ↔ FStock.named L s x∈(D.pick i).all := by
  simp only [table,task,decide_eq_true_eq,pending_iff _ _ s,DBook.newMask_receipt]

theorem free_at (i : Fin j) (s : Bool) (x : Fin b) :
    D.free i (FStock.named L s x) =
    (D.before i (FStock.named L s x) && !table D (i,x)) := by
  have a : FStock.named L s x≠L.special := by
    cases s
    · exact L.left_active _
    · exact L.right_active _
  apply Bool.eq_iff_iff.mpr
  simp only [DBook.free,Bool.and_eq_true,decide_eq_true_eq,
    SideLayout.DIndexReceipt.after_free,Bool.not_eq_true']
  rw [and_iff_left a,←selected_iff D i s x]; simp

theorem vacant_at (i : Fin j) (s : Bool) (x : Fin b) :
    vacant L (freeWalls D) s i x =
    (D.before i (FStock.named L s x) && !table D (i,x)) := by
  rw [←free_at]
  simp [vacant,freeWalls]

theorem take_labels (R : Resources (eligible D) q) (A : Deck j b)
    (many : R.enough A) :
    ∃ P : ∀ i,L.DIndexReceipt (D.before i) q, R.Scored A (table (replacePick D P)) := by
  have nd (i) : (eligible D i).Nodup := (List.nodup_finRange b).filter _
  have len (i) : (eligible D i).length≤b := by
    unfold eligible SideLayout.eligible
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨ω,T,hT⟩ := R.choose A many nd len
  have sub (i) : sample (eligible D) ω i ⊆ L.eligible (D.before i) :=
    fun _ ha => (List.mem_filter.mp ha).1
  let P := T.receipt L D.before sub
  have e : table (replacePick D P) = T.pickBit := by
    funext a
    obtain ⟨i,x⟩ := a
    apply Bool.eq_iff_iff.mpr
    rw [selected_iff _ _ false]
    change Projection.site L false x ∈ L.pairSlots (T.kept i) ↔ decide (x∈T.kept i) = true
    rw [Projection.pairSlot_site,decide_eq_true_eq]
  exact ⟨P,by rw [e]; exact hT⟩

end BHPT.PathCase.StageG.Arm
