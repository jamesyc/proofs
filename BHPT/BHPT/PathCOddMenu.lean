module
public import BHPT.PathCOddReserve

@[expose] public section

/-! Convert a bounded fixed physical recipe into an original-address
menu. Its interior list consists only of actual vacant labels. No
availability assumption is imposed on the installed endpoints. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {b m : Nat} {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} (A : Exterior C b)

structure OddMenuRecipe (A : Exterior C b) (a : CropAddress C)
    (raw : Fin m→Fin (hostOrder b)→Bool) where
  inner : List (Fin (originalLength a+1)×Fin (hostOrder b))
  pos : ∀ p∈inner,0<p.1.val ∧ p.1.val<originalLength a
  posNodup : (inner.map Prod.fst).Nodup
  siteNodup : (leftEnd A a::(inner.map Prod.snd)++[rightEnd A a]).Nodup
  available : ∀ p∈inner,raw a.1 p.2=true

namespace OddMenuRecipe
variable {A} {a : CropAddress C} {raw : Fin m → Fin (hostOrder b) → Bool}
    (R : OddMenuRecipe A a raw)

def pairs := (0,leftEnd A a)::R.inner++[(Fin.last (originalLength a),rightEnd A a)]

theorem pos_distinct (long : 0<originalLength a) : (R.pairs.map Prod.fst).Nodup := by
  have nl (p : Fin (originalLength a+1)×Fin (hostOrder b)) (hp : p∈R.inner) :
     p.1≠(0:Fin (originalLength a+1)) := by
    have h := (R.pos p hp).1
    intro e
    rw [e] at h
    exact (Nat.lt_irrefl 0) h
  have nr (p : Fin (originalLength a+1)×Fin (hostOrder b)) (hp : p∈R.inner) :
     p.1≠Fin.last (originalLength a) := by
    have h := (R.pos p hp).2
    intro e
    rw [e] at h
    exact (Nat.lt_irrefl _) h
  have ends : (0:Fin (originalLength a+1))≠Fin.last (originalLength a) := by
    intro h
    exact (Nat.ne_of_lt long) (congrArg Fin.val h)
  simp only [pairs,List.map_cons,List.map_append,List.map_nil]
  change (0::(R.inner.map Prod.fst)++[Fin.last (originalLength a)]).Nodup
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨R.posNodup,by simp,?_⟩⟩
  · intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨p,hp,e⟩ := List.mem_map.mp h
      exact nl p hp e
    · exact ends (List.mem_singleton.mp h)
  · intro x hx y hy e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact nr p hp (e.trans (List.mem_singleton.mp hy))

def menu (long : 0<originalLength a) : FixedMenu (hostOrder b) (originalLength a) :=
  FixedMenu.ofPairs (leftEnd A a) R.pairs (R.pos_distinct long) (by
    simpa [pairs] using R.siteNodup)

theorem writes (long : 0<originalLength a)
    (p : Fin (originalLength a+1)×Fin (hostOrder b)) (hp : p∈R.pairs) :
    p.1∈(R.menu long).fixed ∧ (R.menu long).names p.1=p.2 := by
  refine ⟨List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  exact FixedMenu.ofPairs_name _ _ _ _ _ _ (show (p.1,p.2)∈R.pairs from hp)

theorem fixed_left (long : 0<originalLength a) :
    (0:Fin (originalLength a+1))∈(R.menu long).fixed ∧
      (R.menu long).names 0=leftEnd A a :=
  R.writes long (0,leftEnd A a) (List.mem_cons_self ..)

theorem fixed_right (long : 0<originalLength a) :
    Fin.last (originalLength a)∈(R.menu long).fixed ∧
      (R.menu long).names (Fin.last (originalLength a))=rightEnd A a :=
  R.writes long (Fin.last (originalLength a),rightEnd A a)
    (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)))

/-- Given exact graph adjacency for each consecutive fixed pair, the
whole held-edge list is live. In particular no accidental extra fixed
edge may enter the bill. -/
theorem edge_live (long : 0<originalLength a)
    (adj : ∀ i : Fin (originalLength a),i.castSucc∈(R.menu long).fixed →
      i.succ∈(R.menu long).fixed →
      A.residual.Adj ((R.menu long).names i.castSucc) ((R.menu long).names i.succ)) :
    (R.menu long).heldEdges⊆A.residual.edges := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  have set := ((R.menu long).fixedEdges_mem _).mp i.property
  exact A.residual.mem_edge_of_adj _ (adj i.val set.1 set.2)

def toNamed (long : 0<originalLength a)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false)
    (adj : ∀ i : Fin (originalLength a),i.castSucc∈(R.menu long).fixed →
      i.succ∈(R.menu long).fixed →
      A.residual.Adj ((R.menu long).names i.castSucc) ((R.menu long).names i.succ)) :
    Named A where
  addr := a
  menu := R.menu long
  raw _ := raw a.1
  live := R.edge_live long adj
  start := R.fixed_left long
  last := R.fixed_right long
  rawOld _ := closed a.1
  fixedOld := by
    intro i hi low high x hx same
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp hi
    rcases List.mem_cons.mp hp with he| hp
    · rw [he] at eq
      subst i
      exact (Nat.lt_irrefl 0) low
    rcases List.mem_append.mp hp with hp|he
    · subst i
      have h := R.available p hp
      have name := (R.writes long p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))).2
      rw [←name,same,closed _ x hx] at h
      exact Bool.noConfusion h
    · have he := List.mem_singleton.mp he
      rw [he] at eq
      subst i
      exact (Nat.lt_irrefl _) high

end OddMenuRecipe
end BHPT.PathCase.CPrecharge
