module
public import BHPT.SmallCoreRegularRoster

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan
variable {F : Family m} {n R : Nat} {δ : Rat}

/-- Scan whole rows, stopping at the first complete width past the target.
If the target was missed, no unchosen row still has a good entry. -/
theorem select_rows {α : Type} (g : α→Bool) (q : Rat) (q0 : 0≤q)
    (b : Nat) (C : List (List α)) (rows : ∀ B∈C,B.length=b) :
    ∃ W L : List (List α), (W++L).Perm C ∧
      (W.flatten.length:Rat)≤q+(b:Rat) ∧
      (∀ B∈W, ∃ i∈B,g i=true) ∧
      (q≤(W.flatten.length:Rat) ∨ ∀ i∈L.flatten,g i≠true) := by
  induction C with
  | nil =>
    refine ⟨[],[],.rfl,?_,by simp,.inr (by simp)⟩
    have bz : 0≤(b:Rat) := Rat.natCast_nonneg
    simp
    grind
  | cons B C ih =>
    obtain ⟨W,L,p,upper,ready,done⟩ := ih (fun A h => rows A (List.mem_cons_of_mem _ h))
    have skip : (W++B::L).Perm (B::C) := List.perm_middle.trans (p.cons B)
    by_cases enough : q≤(W.flatten.length:Rat)
    · exact ⟨W,B::L,skip,upper,ready,.inl enough⟩
    have missed := done.resolve_left enough
    by_cases found : ∃ i∈B,g i=true
    · refine ⟨B::W,L,p.cons B,?_,?_,.inr missed⟩
      · rw [List.flatten_cons,List.length_append,rows B (by simp),Rat.natCast_add]
        grind
      · intro A ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact found
        · exact ready _ h
    · refine ⟨W,B::L,skip,upper,ready,.inr ?_⟩
      intro i hi
      rw [List.flatten_cons] at hi
      rcases List.mem_append.mp hi with hb|hl
      · exact fun h => found ⟨i,hb,h⟩
      · exact missed _ hl

variable {L B : List (Fin m)}

theorem Row.diameter (A : Row F n R δ B) (p : Scale n R δ)
    (i : Fin m) (hi : i∈B) (j : Fin m) (hj : j∈B) :
    ((F i).size:Rat)<((F j).size:Rat)+BlockClass.precision R*(n:Rat) := by
  let G := BlockClass.originalBlock F B A.len
  have cell := (BlockClass.same_code_profiles G R n A.key A.same).1
  have pos := Rat.mul_pos (BlockClass.precision_pos p.Rpos) (Rat.natCast_pos.mpr p.npos)
  have band (x : Fin m) (hx : x∈B) :
      (A.key.sizeBin:Rat)*(BlockClass.precision R*(n:Rat))≤((F x).size:Rat) ∧
      ((F x).size:Rat)<((A.key.sizeBin:Rat)+1)*(BlockClass.precision R*(n:Rat)) := by
    obtain ⟨k,rfl⟩ := List.get_of_mem hx
    have a := size_band G _ _ pos _ cell (Fin.cast A.len k)
    simpa [G,BlockClass.originalBlock] using a
  have lo := (band j hj).1
  have up := (band i hi).2
  rw [Rat.add_mul,Rat.one_mul] at up
  grind

structure Choice (A : Roster F n R δ L) (g : Fin m→Bool) (q : Rat) where
  donors : List (List (Fin m))
  regular : List (List (Fin m))
  split : (donors++regular).Perm A.blocks
  low : q≤(donors.flatten.length:Rat)
  high : (donors.flatten.length:Rat)≤q+(width n R:Rat)
  selected : ∀ B∈donors,∃ i∈B,g i=true

theorem Roster.choose (A : Roster F n R δ L) (g : Fin m→Bool) (q : Rat) (q0 : 0≤q)
    (supply : q+(A.debris.length:Rat)≤((L.filter g).length:Rat)) :
    Nonempty (Choice A g q) := by
  obtain ⟨W,D,p,cap,found,last⟩ :=
    select_rows g q q0 (width n R) A.blocks (fun B h => (A.rows B h).len)
  refine ⟨⟨W,D,p,?_,cap,found⟩⟩
  rcases last with yes|no
  · exact yes
  have split := ((p.flatten.append_right A.debris).trans A.cover).filter g
  have none : D.flatten.filter g=[] := List.filter_eq_nil_iff.mpr no
  have sz := split.length_eq
  rw [List.flatten_append,List.filter_append,List.filter_append,none,List.append_nil,
    List.length_append] at sz
  have upper := Rat.natCast_le_natCast.mpr (Nat.add_le_add
    (List.length_filter_le g W.flatten) (List.length_filter_le g A.debris))
  rw [sz,Rat.natCast_add] at upper
  grind

namespace Choice
variable {A : Roster F n R δ L} {g : Fin m→Bool} {q : Rat} (c : Choice A g q)

theorem exact_cover :
    (c.donors.flatten++c.regular.flatten++A.debris).Perm L := by
  rw [← List.flatten_append]
  exact (c.split.flatten.append_right _).trans A.cover

theorem paid_rows : ∀ B∈c.donors++c.regular, Nonempty (Row F n R δ B) :=
  fun B h => ⟨A.rows B (c.split.mem_iff.mp h)⟩

theorem count :
    c.regular.flatten.length = c.regular.length*width n R := by
  suffices ∀ D : List (List (Fin m)),(∀ B∈D,B.length=width n R) →
      D.flatten.length=D.length*width n R from
    this _ (fun B h => (A.rows B (c.split.mem_iff.mp (List.mem_append_right _ h))).len)
  intro D
  induction D with
  | nil => simp
  | cons B D ih =>
    intro h
    rw [List.flatten_cons,List.length_append,ih (fun X x => h X (List.mem_cons_of_mem _ x)),
      h B (by simp),List.length_cons,Nat.succ_mul,Nat.add_comm]
end Choice
end BHPT.SmallCore.Regular
