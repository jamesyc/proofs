module
public import BHPT.PathChestReserve

@[expose] public section

/-! Short-cycle trades. A side (i,i+1) on an existing k-cycle
has a new opposite vertex k+i. The negative column pays the
parked edges alone, the positive column the same edges and the
original sides. The two finite perimeter diagrams, all role checks
and their actual maximum back-degrees are checked by the kernel. -/
namespace BHPT.PathCase.Engine

def roundRole (n : Nat) : Role :=
  if n % 3 = 0 then .x else if n % 3 = 1 then .y else .z

def ringColor (k i : Nat) : Role :=
  if i < k then roundRole i else (roundRole (i-k)).next.next

def circuit (k : Nat) : Stock Nat :=
  (List.range k).map fun i => (i,(i+1)%k)

structure Collar (k : Nat) where
  plan : Pattern
  initial : plan.start = k
  order : plan.stop ≤ 18
  entries : plan.lines.length ≤ 33
  paint : ∀ i, i < k → plan.paint i = roundRole i
  switches : Trade plan.lines (circuit k)

namespace Collar

def neg6 : List (Face Nat) :=
  [⟨0,11,6⟩,⟨1,6,7⟩,⟨2,7,8⟩,⟨3,8,9⟩,⟨4,9,10⟩,⟨5,10,11⟩,
   ⟨6,10,8⟩]

def pos6 : List (Face Nat) :=
  [⟨0,1,6⟩,⟨1,2,7⟩,⟨2,3,8⟩,⟨3,4,9⟩,⟨4,5,10⟩,⟨5,0,11⟩,
   ⟨6,7,8⟩,⟨8,9,10⟩,⟨6,10,11⟩]

def plan6 : Pattern where
  start := 6
  stop := 12
  paint := ringColor 6
  lines := neg6.flatMap Face.blocks
  size := by decide
  legal := by decide +kernel
  simple := by decide +kernel
  sparse := by decide +kernel

def rule6 : Collar 6 where
  plan := plan6
  initial := rfl
  order := by decide +kernel
  entries := by decide +kernel
  paint := fun i h => ite_eq_left h
  switches := ⟨⟨neg6,.refl _⟩,⟨pos6,by decide +kernel⟩⟩

def neg9 : List (Face Nat) :=
  [⟨0,17,9⟩,⟨1,9,10⟩,⟨2,10,11⟩,⟨3,11,12⟩,⟨4,12,13⟩,⟨5,13,14⟩,⟨6,14,15⟩,⟨7,15,16⟩,⟨8,16,17⟩,
   ⟨9,13,11⟩,⟨9,16,14⟩]

def pos9 : List (Face Nat) :=
  [⟨0,1,9⟩,⟨1,2,10⟩,⟨2,3,11⟩,⟨3,4,12⟩,⟨4,5,13⟩,⟨5,6,14⟩,⟨6,7,15⟩,⟨7,8,16⟩,⟨8,0,17⟩,
   ⟨9,10,11⟩,⟨11,12,13⟩,⟨9,13,14⟩,⟨14,15,16⟩,⟨9,16,17⟩]

def plan9 : Pattern where
  start := 9
  stop := 18
  paint := ringColor 9
  lines := neg9.flatMap Face.blocks
  size := by decide
  legal := by decide +kernel
  simple := by decide +kernel
  sparse := by decide +kernel

def rule9 : Collar 9 where
  plan := plan9
  initial := rfl
  order := by decide +kernel
  entries := by decide +kernel
  paint := fun i h => ite_eq_left h
  switches := ⟨⟨neg9,.refl _⟩,⟨pos9,by decide +kernel⟩⟩

end Collar

/-- Only simplicity in the *physical* labels is needed. Actual
host membership of the old sides is deliberately not imposed:
the trade will work for every requested core subgraph. -/
def Rim {b : Nat} (H : ArcStock b) : Prop :=
  ∃ k, (k = 6 ∨ k = 9) ∧ ∃ seed : Nat → Site b,
    (∀ i, i < k → (seed i).1 = roundRole i) ∧
    (∀ i, i < k → ∀ j, j < k → (seed i).2 = (seed j).2 → i = j) ∧
    ((circuit k).map (relabel seed)).Perm H

variable {b D : Nat} {E H : ArcStock b}

theorem Rim.trade (h : Rim H) (valid : Valid E) (rich : Reach E D)
    (ban : List (Fin b)) (room : ban.length + 18 ≤ D) :
    ∃ B, Planted E ban 33 B ∧ Trade B H := by
  obtain ⟨k,hk,f,roles,inj,p⟩ := h
  have avail : Nonempty (Collar k) := by
    rcases hk with rfl|rfl
    · exact ⟨Collar.rule6⟩
    · exact ⟨Collar.rule9⟩
  obtain ⟨U⟩ := avail
  have paint : ∀ i, i < U.plan.start → (f i).1 = U.plan.paint i := by
    rw [U.initial]
    intro i hi
    exact (roles _ hi).trans (U.paint _ hi).symm
  obtain ⟨g,q⟩ := U.plan.extend f ban valid rich
    (Nat.le_trans (Nat.add_le_add_left U.order _) room) paint (by rw [U.initial];exact inj)
  refine ⟨U.plan.lines.map (relabel g),q.planted.weak (fun _ h => h) U.entries,?_⟩
  apply (U.switches.image g).perm
  apply List.Perm.trans _ p
  apply List.Perm.of_eq
  apply List.map_congr_left
  rintro ⟨x,y⟩ he
  obtain ⟨i,hi,e⟩ := List.mem_map.mp he
  have xk := List.mem_range.mp hi
  have yk := Nat.mod_lt (i+1) (Nat.lt_of_le_of_lt (Nat.zero_le _) xk)
  rw [← e]
  exact Prod.ext (q.fixed _ (U.initial.symm ▸ xk)) (q.fixed _ (U.initial.symm ▸ yk))

end BHPT.PathCase.Engine
