module
public import BHPT.PathChestRimLoss

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

/-- No outer pair remains, every inner edge remains, and even a
postselected sublist of the inner labels loses at most two fans. -/
structure Cleared (v : Data b) (D : List (Trio b)) (ε : Rat) (Y : ArcStock b) : Prop where
  sub : Y ⊆ residual v.E D
  valid : Valid Y
  clean : Y.Nodup
  balanced : Balanced Y
  annulus : ∀ e ∈ Y, ¬outer v.O e
  inner : ∀ e ∈ v.E, e.1.2 ∈ v.I → e.2.2 ∈ v.I → e ∈ Y
  fee : ∀ u ∈ sites v.O, ∀ c, ∀ L : List (Fin b), L.Nodup → L ⊆ v.I →
    Near (Round.neighbours Y c L [u]) (Round.neighbours (residual v.E D) c L [u]) (ε+ε)
  payment : ∃ X, Tiled X ∧ (X ++ Y).Perm (residual v.E D)

theorem settle (s : Split v) (a : Sweep v Z ε g D)
    (fee : 0 ≤ ε) {B : List (Chip b)} (q : Draw (residual v.E D) v.I v.O B) :
    Cleared v D ε (rest (residual v.E D) B) := by
  let R := residual v.E D
  have nd : (B.map Prod.fst).Nodup := q.chosen.symm ▸ a.clean.filter _
  have simple : (spend B).Nodup := no_repeat s nd
    (fun k hk => ⟨(edge_mem q hk).2,(q.allowed k hk).1⟩) q.safe
  have ex := Binary.complement_partition a.clean simple (spend_sub q a.valid)
  have sub : rest R B ⊆ R := fun _ h => (rest_mem.mp h).1
  refine ⟨sub,fun _ h => a.valid _ (sub h),a.clean.filter _,
    Balanced.remaining (a.balanced.perm ex.symm) (spend_tiled B).balanced,
    fun _ h => no_outer q h,fun _ he p m => kept s q (a.intact _ he p m) p m,
    ?_,⟨_,spend_tiled B,ex⟩⟩
  intro u hu c L n l
  have m := at_site.mp hu
  have lsub : B.map Prod.fst ⊆ rim v.O R := by rw [q.chosen];exact fun _ h => h
  have a1 := ban_bound a.outer m a.valid nd lsub true
  have a2 := ban_bound a.outer m a.valid nd lsub false
  have low := debit_count q s m n l c
  rw [rat_append] at low
  have up := neighbours_mono sub c L [u]
  constructor <;> grind only

theorem corner_budget (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ)
    (reg : Regular v.E (domain v) v.I v.p d)
    (room : ε+ε+(ε+mass v.I*(2*g)+v.ρ*v.ρ*(d*mass v.I)) <
      v.ρ*v.ρ*(v.p^2*mass v.I)) :
    rich (residual v.E D) v.I v.O ε := by
  intro e he
  obtain ⟨h,x,y⟩ := rim_iff.mp he
  have o := a.valid _ h
  have k := (a.corners rate reg (u:=e.1) (w:=e.2) (at_site.mpr x) (at_site.mpr y)
    (c:=e.1.1.prev) e.1.1.no_reverse (by rw [← o.1];exact e.1.1.next.neq) o.2).down
  grind only

theorem clear_outer (s : Split v) (a : Sweep v Z ε g D) (fee : 0 ≤ ε)
    (rate : 0 ≤ v.ρ) (reg : Regular v.E (domain v) v.I v.p d)
    (room : ε+ε+(ε+mass v.I*(2*g)+v.ρ*v.ρ*(d*mass v.I)) <
      v.ρ*v.ρ*(v.p^2*mass v.I)) : ∃ Y, Cleared v D ε Y := by
  obtain ⟨B,q⟩ := greedy a.outer a.valid (List.nodup_append.mp s.simple).1
    (corner_budget a rate reg room) a.clean
  exact ⟨_,settle s a fee q⟩

theorem Cleared.finish (q : Cleared v D ε Y) (a : Round.Partial v D)
    (f : Tiled Y) : Tiled v.E := by
  obtain ⟨_,p,e⟩ := q.payment
  exact a.finish ((p.add f).perm e)

theorem Cleared.inherited (q : Cleared v D ε Y) (s : Split v) (a : Sweep v Z ε g D)
    (reg : Regular v.E (domain v) v.I v.p d)
    (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g) (hu : u ∈ sites v.O)
    {F : List (Site b)} {c : Role} (small : F.length ≤ 2) (use : Admissible c (u::F))
    (sub : F ⊆ sites (domain v)) :
    Near (Round.neighbours Y c (focus v c F) [u])
      (v.ρ*(v.p^(F.length+1)*mass v.I)) (ε+ε+(ε+mass v.I*g+v.ρ*(d*mass v.I))) :=
  (q.fee u hu c _ ((List.nodup_append.mp s.simple).1.filter _)
    (fun _ h => (List.mem_filter.mp h).1)).combine (a.masked reg rate g0 hu small use sub)

end BHPT.PathCase.Engine.Clear
