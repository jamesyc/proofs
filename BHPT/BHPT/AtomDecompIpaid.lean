module
public import BHPT.AtomDecompIadjacency

@[expose] public section

/-! Incidence of a *paid* endpoint in the final merged ordinary family
is exactly Flow's one-site diagnostic. In particular no mark can
disappear upon replacing a main assignment by a reserve assignment. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase
variable {g K w l n : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder n)) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K (hostOrder n)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder n)) (Q : PaidOrdinaryAtoms ((S.trim C high ok).templates I))

noncomputable def slot (t : Tip C) : Fin g × Fin (hostOrder n) :=
  (t.1.1,(S.exterior C high ok I Q).image t.1.1 (tipVertex C t))

noncomputable def picked (z : (S.trim C high ok).body.Cell) :=
  (((S.trim C high ok).templates I z.1).guest,(Q.pick z.1).atFree z.2)

theorem slot_exact (t : Tip C) :
    S.slot C high ok I Q t=S.picked C high ok I Q (S.locator C high ok t) :=
  Prod.ext (S.tip_guest C high ok I t).symm
    ((S.trim C high ok).at_ordinary I Q (S.located C high ok t))

theorem slot_injective {t r} (h : S.slot C high ok I Q t=S.slot C high ok I Q r) : t=r := by
  rw [S.slot_exact,S.slot_exact] at h
  exact S.locator_injective C high ok ((S.trim C high ok).no_collision I Q _ _
    (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable def registered := (tipList C).map (S.slot C high ok I Q)

theorem registered_nodup : (S.registered C high ok I Q).Nodup :=
  List.pairwise_map.mpr ((tip_nodup C).imp (fun ne e => ne (S.slot_injective C high ok I Q e)))

theorem registered_count : (S.registered C high ok I Q).length=tipsDue C := by
  rw [registered,List.length_map,tip_count]

theorem registered_mark (i y) : (i,y)∈S.registered C high ok I Q ↔
    paidMark Q (S.mark C high ok I) i y := by
  rw [registered,List.mem_map]
  constructor
  · rintro ⟨t,_,e⟩
    rw [S.slot_exact] at e
    exact ⟨_,_,congrArg Prod.fst e,(S.mark_iff C high ok I _ _).mpr ⟨t,rfl⟩,congrArg Prod.snd e⟩
  · rintro ⟨a,z,p,m,q⟩
    obtain ⟨t,e⟩ := (S.mark_iff C high ok I a z).mp m
    refine ⟨t,tip_mem _ _,?_⟩
    rw [S.slot_exact,e]
    exact Prod.ext p q

theorem actual_marked_sum (i : Fin g) (y : Fin (hostOrder n)) :
    (Q.choices.map (markedSlot (S.mark C high ok I) i y)).sum =
      if (i,y)∈S.registered C high ok I Q then 1 else 0 := by
  classical
  rw [paid_marked_slot]
  by_cases h : (i,y)∈S.registered C high ok I Q
  · rw [ite_eq_left h,ite_eq_left ((S.registered_mark C high ok I Q i y).mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun q => h ((S.registered_mark C high ok I Q i y).mpr q))]

theorem actual_pair (i) (a : Fin (C i).count) :
    let E := S.exterior C high ok I Q
    let u := E.image i (((C i).request a).site 0)
    let v := E.image i (((C i).request a).site (Fin.last ((C i).kind a).length))
    u≠v ∧ (i,u)∈S.registered C high ok I Q ∧ (i,v)∈S.registered C high ok I Q := by
  exact ⟨fun e => tipVertex_distinct C ⟨i,a⟩ ((S.exterior C high ok I Q).injective
    i _ _ ((C i).keeps_endpoints a).1 ((C i).keeps_endpoints a).2 e),
    List.mem_map.mpr ⟨(⟨i,a⟩,false),tip_mem _ _,rfl⟩,
    List.mem_map.mpr ⟨(⟨i,a⟩,true),tip_mem _ _,rfl⟩⟩

end BHPT.AtomPrep.Parity.Program
