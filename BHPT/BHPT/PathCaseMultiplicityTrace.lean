module
public import BHPT.PathCaseMultiplicityOrdinaryDates

@[expose] public section

/-! Recover the actual date of an accepted coordinate from the
matching ledger, not from its pre-proposal uniforms or a relaxed
existence result. -/
namespace BHPT.PathCase
open Coins Nibble
variable {v m : Nat} {G : Hypergraph v m}

def traceUse (A : List (Fin m)) : List (History G)→Nat→Bool
  | a::b::_,0=>historyRead a b [A]
  | _::T,n+1=>traceUse A T n
  | _,_=>false

theorem trace_use_from_actual (C : List (BoundedStep (History G))) (H : History G)
    (kind : ∀ c∈C,∀ h,
      ∀ y∈c.trial h,∃ ω,y.1=nextHistory h ω)
    (z : List (History G)×Rat) (hz : z∈histories (C.map BoundedStep.trial) H)
    (last : History G) (hLast : z.1.getLast?=some last)
    (e : Fin m) (hi : e∈last.1.matching) (old : e∉H.1.matching)
    (A : List (Fin m)) (ea : e∈A) :
    ∃ j<C.length,traceUse A z.1 j=true := by
  induction C generalizing H z last with
  | nil =>
    have eq := List.mem_singleton.mp hz
    have q : H=last := by
      apply Option.some.inj
      simpa only [eq,List.getLast?_singleton] using hLast
    exact False.elim (old (q.symm ▸ hi))
  | cons c C ih =>
    obtain ⟨y,hy,k⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp k
    have root := histories_root (C.map BoundedStep.trial) y.1 x hx
    obtain ⟨ω,eq⟩ := kind c (by simp) H y hy
    cases h : x.1 with
    | nil => simp [h] at root
    | cons next tail =>
      have stepEq : next=nextHistory H ω := (Option.some.inj (by simpa [h] using root)).trans eq
      have lastTail : x.1.getLast?=some last := by
        simpa only [h,List.getLast?_cons_cons] using hLast
      by_cases hit : e∈next.1.matching
      · rw [stepEq] at hit
        change e∈H.1.matching++selected H.1 (fun e=>ω (.inl e)) at hit
        have eh := (List.mem_append.mp hit).resolve_left old
        refine ⟨0,by simp,?_⟩
        change traceUse A (H::next::tail) 0=true
        rw [stepEq]
        change (A.any fun e=>decide (e∈selected H.1 (fun e=>ω (.inl e)))) && true=true
        exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨e,ea,decide_eq_true eh⟩,rfl⟩
      · have old' : e∉y.1.1.matching := by
          intro mem
          have e' : next=y.1 := Option.some.inj (by simpa [h] using root)
          exact hit (e'.symm ▸ mem)
        obtain ⟨j,jlt,ht⟩ := ih y.1 (fun c hc=>kind c (by simp [hc])) x hx last lastTail hi old'
        exact ⟨j+1,by simp; omega,by simpa only [h,traceUse] using ht⟩

theorem CalibratedHistorySpec.actual_date
    {ι : Type} {J B N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {s lam r u t rb tb : Rat}
    (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)
    (z : List (History G)×Rat) (hz : z∈histories (C.steps.map BoundedStep.trial) (initial G,[]))
    (last : History G) (hLast : z.1.getLast?=some last)
    (e : Fin m) (hi : e∈last.1.matching) (A : List (Fin m)) (ea : e∈A) :
    ∃ j : Fin J,traceUse A z.1 j.val=true := by
  have kind : ∀ c∈C.steps,∀ h,∀ y∈c.trial h,∃ ω,y.1=nextHistory h ω := by
    intro c hc h y hy
    obtain ⟨day,_,rfl⟩ := List.mem_map.mp hc
    rw [C.stock_trial] at hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨u.1,rfl⟩
  obtain ⟨j,hj,a⟩ := trace_use_from_actual C.steps (initial G,[]) kind z hz last hLast e hi
    (by exact List.not_mem_nil) A ea
  rw [C.steps_length] at hj
  exact ⟨⟨j,hj⟩,a⟩

end BHPT.PathCase
