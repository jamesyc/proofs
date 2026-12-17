module
public import BHPT.PinColor

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
variable {α : Type}

/-- A walk lists the successive vertices after its first vertex.
Neither simplification nor parity is hidden in the definition. -/
def Trajectory (step : α→α→Prop) (x y : α) : List α→Prop
  | [] => x=y
  | z::L => step x z ∧ Trajectory step z y L

inductive Connected (step : α→α→Prop) : α→α→Prop
  | same (x) : Connected step x x
  | next {x y z} : step x y→Connected step y z→Connected step x z

theorem connect_of_walk {step : α→α→Prop} {x y : α} {L : List α}
    (p : Trajectory step x y L) : Connected step x y := by
  induction L generalizing x with
  | nil => exact p ▸ .same x
  | cons z L ih => exact .next p.1 (ih p.2)

theorem connect_trans {step : α→α→Prop} {x y z : α}
    (a : Connected step x y) (b : Connected step y z) : Connected step x z := by
  induction a with
  | same => exact b
  | next e _ ih => exact .next e (ih b)

theorem connect_symm {step : α→α→Prop} (sym : ∀ {x y},step x y→step y x)
    {x y : α} (a : Connected step x y) : Connected step y x := by
  induction a with
  | same => exact .same _
  | next e _ ih => exact connect_trans ih (.next (sym e) (.same _))

theorem simple_suffix {step : α→α→Prop} {x y u : α} {A B L : List α}
    (walk : Trajectory step x y L) (nd : (x::L).Nodup)
    (h : x::L=A++u::B) : Trajectory step u y B ∧ (u::B).Nodup := by
  induction A generalizing x L with
  | nil =>
    have k := List.cons.inj h
    obtain ⟨rfl,rfl⟩ := k
    exact ⟨walk,nd⟩
  | cons a A ih =>
    cases L with
    | nil =>
      have k := congrArg List.length h
      simp at k
    | cons z L =>
      exact ih walk.2 (List.nodup_cons.mp nd).2 (List.cons.inj h).2

/-- Any connection has a genuine simple witness, by shortening at
the last occurrence of the new starting vertex. -/
theorem connects_by_simple {step : α→α→Prop} {x y : α} (c : Connected step x y) :
    ∃ L,Trajectory step x y L ∧ (x::L).Nodup := by
  classical
  induction c with
  | same => exact ⟨[],rfl,by simp⟩
  | @next x z y e s ih =>
    obtain ⟨L,w,nd⟩ := ih
    by_cases fresh : x∈z::L
    · obtain ⟨A,B,h⟩ := List.append_of_mem fresh
      exact ⟨B,simple_suffix w nd h⟩
    · exact ⟨z::L,⟨e,w⟩,List.nodup_cons.mpr ⟨fresh,nd⟩⟩

def Run (step : α→α→Prop) (x : α) (L : List α) : Prop :=
  (∃ y,Trajectory step x y L) ∧ (x::L).Nodup

theorem walk_take {step : α→α→Prop} {x y : α} {L : List α}
    (p : Trajectory step x y L) (d : Nat) : ∃ z,Trajectory step x z (L.take d) := by
  induction d generalizing x y L with
  | zero => exact ⟨x,rfl⟩
  | succ d ih =>
    cases L with
    | nil => exact ⟨x,rfl⟩
    | cons t L =>
      obtain ⟨z,w⟩ := ih p.2
      exact ⟨z,⟨p.1,w⟩⟩

theorem run_take {step : α→α→Prop} {x : α} {L : List α}
    (r : Run step x L) (d : Nat) : Run step x (L.take d) := by
  obtain ⟨⟨y,p⟩,nd⟩ := r
  exact ⟨walk_take p d,(List.Sublist.cons_cons x (List.take_prefix d L).sublist).nodup nd⟩

/-- At any vertex, once the arriving neighbor is fixed, there is at
most one other neighbor. This is implied by the union of two matchings. -/
def TwoPorts (step : α→α→Prop) : Prop :=
  ∀ {p x a b},step x p→step x a→step x b→a≠p→b≠p→a=b

theorem continuation_unique {step : α→α→Prop} (sym : ∀ {x y},step x y→step y x)
    (cap : TwoPorts step) {p x : α} (px : step p x) {A B : List α}
    (a : Run step x A) (b : Run step x B) (pa : p∉A) (pb : p∉B)
    (len : A.length=B.length) : A=B := by
  induction A generalizing p x B with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons z A ih =>
    cases B with
    | nil => simp at len
    | cons w B =>
      obtain ⟨⟨aEnd,ax⟩,aNd⟩ := a
      obtain ⟨⟨bEnd,bx⟩,bNd⟩ := b
      have za : z≠p := by intro e; exact pa (by simp [e])
      have wb : w≠p := by intro e; exact pb (by simp [e])
      have e := cap (sym px) ax.1 bx.1 za wb
      subst w
      have an := List.nodup_cons.mp aNd
      have bn := List.nodup_cons.mp bNd
      have atail : Run step z A := ⟨⟨aEnd,ax.2⟩,an.2⟩
      have btail : Run step z B := ⟨⟨bEnd,bx.2⟩,bn.2⟩
      have a0 : x∉A := fun h => an.1 (List.mem_cons_of_mem _ h)
      have b0 : x∉B := fun h => bn.1 (List.mem_cons_of_mem _ h)
      exact congrArg (z::·) (ih ax.1 atail btail a0 b0 (by simpa only [List.length_cons,Nat.succ.injEq] using len))

theorem run_determined_by_first {step : α→α→Prop} (sym : ∀ {x y},step x y→step y x)
    (cap : TwoPorts step) {x a : α} {A B : List α}
    (hA : Run step x (a::A)) (hB : Run step x (a::B)) (len : A.length=B.length) : A=B := by
  obtain ⟨⟨y,u⟩,nd⟩ := hA
  obtain ⟨⟨z,v⟩,nd'⟩ := hB
  have n := List.nodup_cons.mp nd
  have n' := List.nodup_cons.mp nd'
  exact continuation_unique sym cap u.1 ⟨⟨y,u.2⟩,n.2⟩ ⟨⟨z,v.2⟩,n'.2⟩
    (fun m => n.1 (List.mem_cons_of_mem _ m)) (fun m => n'.1 (List.mem_cons_of_mem _ m)) len

end BHPT.AtomPrep.PinMerge
