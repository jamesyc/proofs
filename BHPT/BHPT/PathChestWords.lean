module
public import BHPT.PathChestSwitchScale

@[expose] public section

/-! A finite, exhaustive language of orientation probes. This
list is deterministic, not sampled and not restricted to successful
tests. Invalid words are discarded before the sample is selected. -/

namespace BHPT.PathCase
namespace ShortWords

variable {α β : Type}

def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: A.flatMap (fun x => (words A n).map (x :: ·))

theorem mem_words (A : List α) (n : Nat) (w : List α) :
    w ∈ words A n ↔ w.length ≤ n ∧ w ⊆ A := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a ws =>
      simp only [words,List.mem_cons,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro (h | ⟨x,hx,L,hL,e,f⟩)
        · cases h
        · subst x; subst L
          have p := (ih ws).mp hL
          exact ⟨p.1, List.cons_subset.mpr ⟨hx,p.2⟩⟩
      · rintro ⟨h,k⟩
        have q := List.cons_subset.mp k
        exact .inr ⟨a,q.1,ws,(ih ws).mpr ⟨h,q.2⟩,rfl,rfl⟩

theorem flat_length (L : List α) (f : α → List β) (n : Nat)
    (h : ∀ a ∈ L, (f a).length = n) :
    (L.flatMap f).length = L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append,h a (by simp),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)), List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem cardinal (A : List α) (n : Nat) :
    (words A n).length ≤ (A.length+1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have e := flat_length A (fun x => (words A n).map (x :: ·))
      (words A n).length (fun x _ => List.length_map _)
    rw [words,List.length_cons,e,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm A.length]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_pos (Nat.succ_pos _))

end ShortWords

inductive Literal (b j : Nat) where
  | side (p : Pole b)
  | cross (x : Fin b) (forward : Bool)
  | mask (g : Fin j) (plus : Bool)
  | task (g : Fin j)
  deriving DecidableEq

variable {b j : Nat} {C : Chest b j}

namespace Literal
def byHost (x : Fin b) : List (Literal b j) :=
  [.side ⟨false,x,false⟩,.side ⟨false,x,true⟩,
   .side ⟨true,x,false⟩,.side ⟨true,x,true⟩,
   .cross x false,.cross x true]

def byGuest (g : Fin j) : List (Literal b j) :=
  [.mask g false,.mask g true,.task g]

def alphabet (b j : Nat) : List (Literal b j) :=
  (List.finRange b).flatMap byHost ++ (List.finRange j).flatMap byGuest

theorem length_alphabet (b j : Nat) : (alphabet b j).length = b*6+j*3 := by
  rw [alphabet,List.length_append,
    ShortWords.flat_length _ _ 6 (fun _ _ => rfl),
    ShortWords.flat_length _ _ 3 (fun _ _ => rfl),
    List.length_finRange,List.length_finRange]

theorem in_alphabet (q : Literal b j) : q ∈ alphabet b j := by
  apply List.mem_append.mpr
  cases q with
  | side p =>
    refine .inl (List.mem_flatMap.mpr ⟨p.base,List.mem_finRange _,?_⟩)
    rcases p with ⟨s,x,d⟩
    cases s <;> cases d <;> simp [byHost]
  | cross x d =>
    refine .inl (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,?_⟩)
    cases d <;> simp [byHost]
  | mask g d =>
    refine .inr (List.mem_flatMap.mpr ⟨g,List.mem_finRange _,?_⟩)
    cases d <;> simp [byGuest]
  | task g =>
    exact .inr (List.mem_flatMap.mpr ⟨g,List.mem_finRange _,by simp [byGuest]⟩)

def atIndex (C : Chest b j) (z : Fin b) : Literal b j → Bool
  | .side _ => true
  | .cross x d => decide ((if d then (x,z) else (z,x)) ∈ C.cross)
  | .mask g s => if s then C.freePlus g z else C.freeMinus g z
  | .task g => decide ((g,z) ∈ C.pending)

def inspect : Literal b j → Option (Pole b)
  | .side p => some p
  | _ => none

abbrev Lawful (L : List (Literal b j)) :=
  ((L.filterMap inspect).map Pole.label).Nodup

def test (C : Chest b j) (L : List (Literal b j)) (h : Lawful L) : SideProbe b :=
  ⟨fun z => L.all (atIndex C z),L.filterMap inspect,h⟩

def compile (C : Chest b j) (L : List (Literal b j)) : Option (SideProbe b) :=
  if h : Lawful L then some (test C L h) else none

def book (C : Chest b j) : List (SideProbe b) :=
  (ShortWords.words (alphabet b j) 8).filterMap (compile C)

theorem admitted (C : Chest b j) (L : List (Literal b j)) (h : Lawful L)
    (size : L.length ≤ 8) : test C L h ∈ book C := by
  apply List.mem_filterMap.mpr
  refine ⟨L,(ShortWords.mem_words _ _ _).mpr ⟨size,fun a _ => in_alphabet a⟩,?_⟩
  simp [compile,h]

theorem complete (C : Chest b j) : Roster (book C) := by
  constructor
  · intro s x
    exact admitted C [.side ⟨s,x,true⟩] (by simp [Lawful,inspect]) (show 1 ≤ 8 by decide)
  · intro s x y ne
    exact admitted C [.side ⟨s,x,true⟩,.side ⟨s,y,false⟩]
      (by simp [Lawful,inspect,Pole.label,ne]) (show 2 ≤ 8 by decide)

theorem eight (C : Chest b j) : ∀ T ∈ book C, T.poles.length ≤ 8 := by
  intro T hT
  obtain ⟨L,hL,h⟩ := List.mem_filterMap.mp hT
  unfold compile at h
  split at h
  · cases h
    exact Nat.le_trans (List.length_filterMap_le ..) ((ShortWords.mem_words _ _ _).mp hL).1
  · cases h

theorem polynomial (C : Chest b j) (base : 10 ≤ b) (guests : j ≤ b) :
    (book C).length ≤ b^16 := by
  apply Nat.le_trans (List.length_filterMap_le ..)
  apply Nat.le_trans (ShortWords.cardinal _ _)
  rw [length_alphabet,show (16:Nat) = 2*8 from rfl,Nat.pow_mul,Nat.pow_two]
  apply Nat.pow_le_pow_left _ 8
  have h := Nat.mul_le_mul_right b base
  omega

end Literal
end BHPT.PathCase
