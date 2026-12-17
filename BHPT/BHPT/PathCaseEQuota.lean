module
public import BHPT.PathCaseERepair
public import BHPT.PathCaseMaskTrim
public import BHPT.PathCaseRouting

@[expose] public section

/-! The chronological exact side-quota repair. Original seven-word
IDs are flipped at most once. A guest cap is enforced by literal
previous writes; each requested side triple survives the budget of
used IDs and saturated guests. -/

namespace BHPT.PathCase.EFlip
open BHPT.SmallCore

structure SwitchTape (k g : Nat) where
  word : Fin k → SevenWord
  guest : Fin k → Fin g

namespace SwitchTape
variable {k g : Nat} (T : SwitchTape k g)

def triple (w : SevenWord) : Bool×Bool×Bool := (w.a2,w.a3,w.a4)

def calls (s : Bool) (W : List (Fin k)) : Int :=
  (W.map fun i => (T.word i).flip.diag s-(T.word i).diag s).sum

def buckets (q : Bool×Bool×Bool) : List (Fin k) :=
  (List.finRange k).filter fun i => decide (triple (T.word i)=q)

def guestStock (i : Fin g) : List (Fin k) :=
  (List.finRange k).filter (fun a => T.guest a==i)

def cappedJobs (V : List (Fin g)) : List (Fin k) := V.flatMap T.guestStock

private theorem late_length (V : List (Fin g)) (r : Nat)
    (budget : ∀ i,(T.guestStock i).length≤r) : (T.cappedJobs V).length≤V.length*r := by
  induction V with
  | nil => simp [cappedJobs]
  | cons i V ih =>
    have a := budget i
    simp only [cappedJobs,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

private theorem cap_advance (W : List (Fin k)) (q : Nat) (a : Fin k)
    (old : ∀ i,column (W.map T.guest) i ≤ q)
    (free : T.guest a ∉ fullColumns (W.map T.guest) q) :
    ∀ i,column ((a::W).map T.guest) i ≤ q := by
  intro i
  by_cases h : T.guest a=i
  · have b : column (W.map T.guest) (T.guest a)<q := by
      apply Classical.byContradiction
      intro no
      apply free
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by omega)⟩
    subst i
    change ((T.guest a)::W.map T.guest).countP (· == T.guest a) ≤ q
    unfold column at b
    simp only [List.countP_cons,beq_self_eq_true,ite_true]
    omega
  · have k := old i
    change ((T.guest a)::W.map T.guest).countP (· == i) ≤ q
    simp [h,column] at k ⊢
    exact k

structure Repair (a b : Int) (N q : Nat) where
  flipped : List (Fin k)
  once : flipped.Nodup
  cap : ∀ i,column (flipped.map T.guest) i≤q
  total : flipped.length≤N
  left : T.calls false flipped=a
  right : T.calls true flipped=b

/-- An actual integer-quota repair with bounded total and bounded
per-guest modifications. Bucket floors apply only to original
triples, and are never assumed after repairs. -/
theorem repair_exact (a b : Int) (N q r t : Nat)
    (parity : a%2=b%2) (measure : potential a b≤2*N)
    (mass : N<(t+1)*q) (guest : ∀ i,(T.guestStock i).length≤r)
    (supply : ∀ w, N+t*r < (T.buckets w).length) :
    Nonempty (T.Repair a b N q) := by
  have go (fuel : Nat) : ∀ (A B : Int) (W : List (Fin k)),
      A=a-T.calls false W → B=b-T.calls true W →
      A%2=B%2 → potential A B≤fuel → potential A B+2*W.length≤2*N →
      W.Nodup → (∀ i, column (W.map T.guest) i≤q) →
      Nonempty (T.Repair a b N q) := by
    intro A B W aEq bEq p f h nd cap
    induction fuel generalizing A B W with
    | zero =>
      have e : potential A B=0 := by omega
      unfold potential at e
      have pos : A=0 := by omega
      have neg : B=0 := by omega
      exact ⟨⟨W,nd,cap,by omega,by omega,by omega⟩⟩
    | succ fuel ih =>
      by_cases finish : A=0 ∧ B=0
      · exact ⟨⟨W,nd,cap,by omega,by omega,by omega⟩⟩
      have nz : A≠0 ∨ B≠0 := by omega
      obtain ⟨l,m,r',better⟩ := mode_exists A B p nz
      let V := fullColumns (W.map T.guest) q
      let Ban := W++T.cappedJobs V
      have wcap : W.length≤N := by omega
      have m' : (W.map T.guest).length<(t+1)*q := by
        rw [List.length_map]
        exact Nat.lt_of_le_of_lt wcap mass
      have vl : V.length≤t := fullColumns_bound _ _ _ m'
      have size : Ban.length≤N+t*r := by
        simp only [Ban,List.length_append]
        exact Nat.add_le_add wcap (Nat.le_trans (T.late_length V r guest) (Nat.mul_le_mul_right r vl))
      let K := T.buckets (l,m,r')
      obtain ⟨i,hi,unused⟩ := exists_mem_outside ((List.nodup_finRange k).filter _)
        (Nat.lt_of_le_of_lt size (supply (l,m,r')))
      have real : triple (T.word i)=(l,m,r') := of_decide_eq_true (List.mem_filter.mp hi).2
      have h₂ : T.guest i∉V := by
        intro hh
        exact unused (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨T.guest i,hh,List.mem_filter.mpr ⟨List.mem_finRange _,beq_self_eq_true _⟩⟩))
      have h₁ : i∉W := fun hh => unused (List.mem_append_left _ hh)
      have eq (s : Bool) : T.calls s (i::W) = delta s l m r'+T.calls s W := by
        simp only [calls,List.map_cons,List.sum_cons,SevenWord.actual_diagonal]
        have r2 := congrArg Prod.fst real
        have r3 := congrArg (fun z => z.2.1) real
        have r4 := congrArg (fun z => z.2.2) real
        change (T.word i).a2=l at r2
        change (T.word i).a3=m at r3
        change (T.word i).a4=r' at r4
        rw [r2,r3,r4]
      let A' := A-delta false l m r'
      let B' := B-delta true l m r'
      apply ih A' B' (i::W)
      · rw [eq]
        dsimp [A']
        omega
      · rw [eq]
        dsimp [B']
        omega
      · exact step_mixed_same_parity l m r' A B p
      · dsimp [A',B']
        omega
      · change potential A' B'+2*(W.length+1)≤2*N
        change potential A' B'+2≤potential A B at better
        omega
      · exact List.nodup_cons.mpr ⟨h₁,nd⟩
      · exact T.cap_advance W q i cap h₂
  exact go (potential a b) a b [] (by simp [calls]) (by simp [calls]) parity
    (Nat.le_refl _) (by simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using measure)
    (by simp) (fun _ => by simp [column])

end SwitchTape
end BHPT.PathCase.EFlip
