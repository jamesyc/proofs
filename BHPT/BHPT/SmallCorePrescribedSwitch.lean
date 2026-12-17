module
public import BHPT.SmallCoreGalvin

@[expose] public section

/-! M §6: literal-copy recoloring of a directed path of distinct colors,
always in reverse order. Color counts are genuinely prescribed. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b p : Nat} (G : BipartiteCopies b b p) (L : Fin b→Fin b→Prop)

structure Paint where
  color : Fin p→Fin b
  legal : ∀ e,L (G.left e) (color e)
  leftOnce : ∀ e f,G.left e=G.left f→color e=color f→e=f
  rightOnce : ∀ e f,G.right e=G.right f→color e=color f→e=f

variable {G L}

def Paint.count (C : Paint G L) (i : Fin b) : Nat :=
  (bucket (List.finRange p) C.color i).length

def Paint.switchable (C : Paint G L) (e : Fin p) (j : Fin b) : Prop :=
  L (G.left e) j ∧ ∀ f,C.color f=j→G.left f≠G.left e ∧ G.right f≠G.right e

def Paint.switch (C : Paint G L) (e : Fin p) (j : Fin b) (h : C.switchable e j) : Paint G L where
  color f := if f=e then j else C.color f
  legal f := by
    by_cases eq : f=e
    · subst f; simpa only [ite_true] using h.1
    · simpa only [ite_eq_right eq] using C.legal f
  leftOnce e' f same c := by
    by_cases a : e'=e
    · subst e'
      by_cases q : f=e
      · exact q.symm
      · rw [ite_eq_left rfl,ite_eq_right q] at c
        exact False.elim ((h.2 f c.symm).1 same.symm)
    · by_cases q : f=e
      · subst f
        rw [ite_eq_right a,ite_eq_left rfl] at c
        exact False.elim ((h.2 e' c).1 same)
      · exact C.leftOnce _ _ same (by simpa only [ite_eq_right a,ite_eq_right q] using c)
  rightOnce e' f same c := by
    by_cases a : e'=e
    · subst e'
      by_cases q : f=e
      · exact q.symm
      · rw [ite_eq_left rfl,ite_eq_right q] at c
        exact False.elim ((h.2 f c.symm).2 same.symm)
    · by_cases q : f=e
      · subst f
        rw [ite_eq_right a,ite_eq_left rfl] at c
        exact False.elim ((h.2 e' c).2 same)
      · exact C.rightOnce _ _ same (by simpa only [ite_eq_right a,ite_eq_right q] using c)

def chip (a i : Fin b) : Int := if i=a then 1 else 0

private theorem bucket_add_head (S : List (Fin p)) (f : Fin p→Fin b) (x : Fin p) (i : Fin b) :
    ((bucket (x::S) f i).length:Int)=((bucket S f i).length:Int)+chip (f x) i := by
  by_cases eq : i=f x
  · simp [bucket,chip,eq]
  · have rev : f x≠i := Ne.symm eq
    simp [bucket,chip,eq,rev]

private theorem bucket_switch (S : List (Fin p)) (nd : S.Nodup) (f : Fin p→Fin b)
    (e : Fin p) (j i : Fin b) :
    ((bucket S (fun x => if x=e then j else f x) i).length:Int)=
      ((bucket S f i).length:Int)+(if e∈S then chip j i-chip (f e) i else 0) := by
  induction S with
  | nil => simp [bucket]
  | cons x S ih =>
    have one := ih (List.nodup_cons.mp nd).2
    rw [bucket_add_head,bucket_add_head,one]
    by_cases eq : x=e
    · subst x
      simp only [ite_true,List.mem_cons_self,ite_eq_right (List.nodup_cons.mp nd).1]
      omega
    · have alt : e∈x::S ↔ e∈S := by simp [Ne.symm eq]
      simp only [alt,ite_eq_right eq]
      omega

theorem Paint.switch_count (C : Paint G L) (e : Fin p) (j : Fin b) (h : C.switchable e j) (i : Fin b) :
    ((C.switch e j h).count i:Int)=(C.count i:Int)+chip j i-chip (C.color e) i := by
  have k := bucket_switch (List.finRange p) (List.nodup_finRange _) C.color e j i
  rw [ite_eq_left (List.mem_finRange _)] at k
  change ((C.switch e j h).count i:Int)=(C.count i:Int)+(chip j i-chip (C.color e) i) at k
  exact k.trans (by omega)

def Paint.arrow (C : Paint G L) (i j : Fin b) : Prop :=
  ∃ e,C.color e=i ∧ C.switchable e j

inductive Route (C : Paint G L) : Fin b→Fin b→List (Fin b)→Prop
  | same (a) : Route C a a [a]
  | step {a d t A} : C.arrow a d→Route C d t A→Route C a t (a::A)

theorem Route.first {C : Paint G L} {a t : Fin b} {A : List (Fin b)}
    (R : Route C a t A) : a∈A := by
  cases R <;> simp

theorem Route.last {C : Paint G L} {a t : Fin b} {A : List (Fin b)}
    (R : Route C a t A) : t∈A := by
  induction R with
  | same a => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Route.restrict_to {C : Paint G L} {a t : Fin b} {A : List (Fin b)}
    (R : Route C a t A) (nd : A.Nodup) (v : Fin b) (hv : v∈A) :
    ∃ B, Route C a v B ∧ B.Nodup ∧ B ⊆ A := by
  induction R with
  | same a =>
    have eq : v=a := by simpa only [List.mem_singleton] using hv
    subst v
    exact ⟨[a],.same a,by simp,fun _ h => h⟩
  | @step a d t A sw _ ih =>
    rcases List.mem_cons.mp hv with same | later
    · subst v
      exact ⟨[a],.same a,by simp,fun x hx => List.mem_cons.mpr (.inl (List.mem_singleton.mp hx))⟩
    · obtain ⟨B,pf,keys,sub⟩ := ih (List.nodup_cons.mp nd).2 later
      exact ⟨a::B,.step sw pf,List.nodup_cons.mpr
        ⟨fun ha => (List.nodup_cons.mp nd).1 (sub ha),keys⟩,
        fun x hx => (List.mem_cons.mp hx).elim
          (fun he => List.mem_cons.mpr (.inl he)) (fun he => List.mem_cons_of_mem _ (sub he))⟩

theorem Route.reverse_perform {C : Paint G L} {a t : Fin b} {A : List (Fin b)}
    (R : Route C a t A) (nd : A.Nodup) :
    ∃ D : Paint G L,
      (∀ e,C.color e∉A → D.color e=C.color e) ∧
      (∀ e,D.color e∉A → D.color e=C.color e) ∧
      (∀ e,D.color e=a → C.color e=a) ∧
      ∀ i,(D.count i:Int)=(C.count i:Int)+chip t i-chip a i := by
  induction R with
  | same a =>
    exact ⟨C,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h,fun _ => by omega⟩
  | @step a d t A sw tail ih =>
    obtain ⟨C',origFix,newFix,incoming,count⟩ := ih (List.nodup_cons.mp nd).2
    obtain ⟨e,source,access⟩ := sw
    have out : a∉A := (List.nodup_cons.mp nd).1
    have notSame : d≠a := fun eq => out (eq ▸ tail.first)
    have old : C'.color e=a := (origFix e (source.symm ▸ out)).trans source
    have can : C'.switchable e d :=
      ⟨access.1,fun f fd => access.2 f (incoming f fd)⟩
    let ret := C'.switch e d can
    refine ⟨ret,?_,?_,?_,?_⟩
    · intro f hf
      have ne : f≠e := by
        intro eq
        exact hf (eq.symm ▸ source.symm ▸ List.mem_cons_self)
      exact (ite_eq_right ne).trans (origFix f (fun ha => hf (List.mem_cons_of_mem _ ha)))
    · intro f hf
      have ne : f≠e := by
        intro eq
        subst f
        exact hf (by change (if e=e then d else C'.color e)∈a::A; simp [tail.first])
      change (if f=e then d else C'.color f)∉a::A at hf
      rw [ite_eq_right ne] at hf
      exact (ite_eq_right ne).trans (newFix f (fun ha => hf (List.mem_cons_of_mem _ ha)))
    · intro f hit
      have ne : f≠e := by
        intro eq
        subst f
        exact notSame (by simpa [ret,Paint.switch] using hit)
      change (if f=e then d else C'.color f)=a at hit
      rw [ite_eq_right ne] at hit
      exact (newFix f (hit.symm ▸ out)).symm.trans hit
    · intro i
      have eq := C'.switch_count e d can i
      change (ret.count i:Int)=_ at eq
      rw [old,count i] at eq
      change (ret.count i:Int) = _
      omega

end BHPT.SmallCore.BipartiteCopies.Prescribed
