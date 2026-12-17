module
public import BHPT.PathChestDispatchPack
public import BHPT.PathCaseATransfer

@[expose] public section

/-! A single observation language for the two transposed Stage-D
catalogues. A bit is indexed by a guest and a matched pair, never by
the individual left and right labels. Outside the eligible set this
bit is identically false, so a negative request is automatic there. -/
namespace BHPT.PathCase.DPair
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments Engine

variable {j b s t : Nat}

structure Grid (j b s t : Nat) where
  addr : Fin s → Fin t → Address j b
  sep : ∀ i x k y, addr i x = addr k y → i=k ∧ x=y

def across (j b : Nat) : Grid j b b j :=
  ⟨fun x i => (i,x),fun _ _ _ _ h => ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩⟩

def down (j b : Nat) : Grid j b j b :=
  ⟨fun i x => (i,x),fun _ _ _ _ h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

structure Probe (s t : Nat) where
  gate : Fin s → Bool
  flags : List (Fin t × Bool)

namespace Probe
variable (Q : Probe s t) (H : Grid j b s t) (E : Fin j → List (Fin b))

def Good (k : Nat) : Prop := Q.flags.length≤k ∧ (Q.flags.map Prod.fst).Nodup

def read (ω : Address j b→Bool) (i : Fin s) : Bool :=
  Q.gate i && Q.flags.all fun p => ω (H.addr i p.1) == p.2

def count (ω : Address j b→Bool) := (List.finRange s).countP (Q.read H ω)

def available (i : Fin s) (x : Fin t) : Bool :=
  decide ((H.addr i x).2 ∈ E (H.addr i x).1)

def valid (i : Fin s) : Bool :=
  Q.gate i && Q.flags.all fun p => available H E i p.1 || !p.2

def asks (i : Fin s) : List (Address j b × Bool) :=
  (Q.flags.filter (fun p => available H E i p.1)).map fun p => (H.addr i p.1,p.2)

def weight (N : Nat) (i : Fin s) : Rat := if Q.valid H E i then (N:Rat)⁻¹ else 0

private theorem inv_nonneg (N : Nat) : (0:Rat) ≤ (N:Rat)⁻¹ := by
  by_cases h : N=0
  · subst N; simp
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h)))

def cell (N : Nat) (i : Fin s) : TestTerm (Address j b) :=
  ⟨Q.asks H E i,Q.weight H E N i,by
    unfold weight
    split
    · exact inv_nonneg N
    · exact Rat.le_refl⟩

def cells (N : Nat) := (List.finRange s).map (Q.cell H E N)

theorem degree (N : Nat) {k : Nat} (h : Q.Good k) :
    ∀ a∈Q.cells H E N, a.weight≤(1:Rat)/(N:Rat) ∧ a.bits.length≤k := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  constructor
  · change Q.weight H E N i ≤ _
    rw [Rat.div_def,Rat.one_mul]
    unfold weight
    split
    · exact Rat.le_refl
    · exact inv_nonneg N
  · change (Q.asks H E i).length≤_
    rw [asks,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) h.1

theorem distinct (N : Nat) {k : Nat} (h : Q.Good k) :
    ∀ a∈Q.cells H E N, (a.bits.map Prod.fst).Nodup := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  change ((Q.asks H E i).map Prod.fst).Nodup
  have a : (Q.flags.map (fun p => H.addr i p.1)).Nodup := by
    rw [← show H.addr i ∘ Prod.fst = (fun p : Fin t × Bool => H.addr i p.1) from rfl,
      ←List.map_map]
    exact h.2.map _ (fun x y ne e => ne (H.sep i x i y e).2)
  rw [asks,List.map_map]
  exact a.sublist (List.Sublist.map (fun p : Fin t × Bool => H.addr i p.1)
    (List.filter_sublist (l:=Q.flags) (p:=fun p => available H E i p.1)))

theorem sparse (N : Nat) (a : Address j b) :
    ((Q.cells H E N).filter fun w => w.inspects a).length≤1 := by
  rw [cells,List.filter_map,List.length_map]
  refine singleton_count_by_unique _ (List.nodup_finRange _) _ ?_
  intro i k _ _ hi hk
  have source (l) (h : (Q.cell H E N l).inspects a=true) : ∃ x, H.addr l x=a := by
    rw [TestTerm.inspects_iff] at h
    change a∈(Q.asks H E l).map Prod.fst at h
    rw [asks,List.map_map] at h
    obtain ⟨p,_,hp⟩ := List.mem_map.mp h
    exact ⟨p.1,hp⟩
  obtain ⟨x,hx⟩ := source i hi
  obtain ⟨y,hy⟩ := source k hk
  exact (H.sep i x k y (hx.trans hy.symm)).1

end Probe
end BHPT.PathCase.DPair
