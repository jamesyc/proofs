module
public import BHPT.AtomDecompHmargin

@[expose] public section

namespace BHPT.AtomPrep.Parity
open PathCase Decomp

variable {T : Tree} {g K w l n c N : Nat} {F : Family g}

namespace Row
variable (R : Row T)

theorem degree_le (x) : R.body.graph.degree x ≤ T.graph.degree (R.get x) := by
  let L := vertices (fun y => R.body.graph.Adj x y)
  have m := degree_le_cover R.body.graph x L (fun _ h => mem_vertices.mpr h)
  have d : (L.map R.get).Nodup := List.pairwise_map.mpr
    ((show L.Nodup from nd _).imp fun h e => h (R.put.injective e))
  have f := neighbors_le_degree T.graph (R.get x) _ d (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (R.adj x z).mp (mem_vertices.mp hz))
  rw [List.length_map] at f
  exact Nat.le_trans m f

theorem internal (P : Bare17 T) (i : Fin 18) (left : 0<i.val) (right : i.val<17) :
    P.label i∉R.gone := by
  intro m
  let p : Fin 17 := ⟨i.val-1,by omega⟩
  let q : Fin 17 := ⟨i.val,by omega⟩
  have a : p.succ=i := Fin.ext (show i.val-1+1=i.val by omega)
  have b : q.castSucc=i := Fin.ext rfl
  have u := T.graph.adj_symm (P.adjacent p)
  have v := P.adjacent q
  rw [a] at u
  rw [b] at v
  have z := P.distinct ((R.only _ m _ u).trans (R.only _ m _ v).symm)
  have eq : i.val-1=i.val+1 := congrArg Fin.val z
  omega

theorem no_pin (P : Bare17 T) (i : Fin 18) (left : 0<i.val) (right : i.val<17)
    (D : Forced R.body K) (high : 2≤D.hubCut) :
    R.number (P.label i)∉D.topology.pinSites := by
  intro h
  obtain ⟨z,m,t⟩ := List.mem_flatMap.mp h
  have e := ((D.sound.pinsExact _ _).mp t).2.2
  have orig := T.graph.adj_symm ((R.adj _ _).mp e)
  rw [R.get_number _ (R.internal P i left right)] at orig
  let L : Run T.graph 17 := ⟨P.label,P.distinct,P.adjacent⟩
  obtain ⟨p,eq⟩ := L.adj_internal (x:=P.label i) ⟨i,left,right,rfl⟩ (P.degreeTwo i) orig
  have deg : T.graph.degree (R.get z)=2 := by
    rcases eq with q|q
    · exact q.2 ▸ P.degreeTwo p.succ
    · exact q.1 ▸ P.degreeTwo p.castSucc
  have small := R.degree_le z
  have large := D.hub_iff.mp m
  omega

/-- A central original name away from the root survives each crop.
There is no loss from disrupting the other 16 positions of that path. -/
theorem bare_margin (P : BarePacking T) (D : Forced R.body K) (high : 2≤D.hubCut) :
    D.topology.pinSites.length+P.count ≤ R.body.size := by
  let t := fun a => if R.number ((P.paths a).label 7)=D.root then
    (8 : Fin 18) else 7
  let y := fun a => R.number ((P.paths a).label (t a))
  have l (a) : 0<(t a).val := by unfold t; split <;> decide
  have r (a) : (t a).val<17 := by unfold t; split <;> decide
  have label (a) : R.get (y a)=(P.paths a).label (t a) :=
    R.get_number _ (R.internal _ _ (l a) (r a))
  have fresh (a) : y a≠D.root := by
    intro h
    have e := label a
    rw [h] at e
    unfold t at e
    split at e
    next eq =>
      have p := R.get_number _ (R.internal (P.paths a) 7 (by decide) (by decide))
      rw [eq] at p
      exact (by decide : (7:Fin 18)≠8) ((P.paths a).distinct (p.symm.trans e))
    next ne =>
      have e' := congrArg R.number e
      rw [R.number_get] at e'
      exact ne e'.symm
  let L := (List.finRange P.count).map y
  have d : L.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun {a b} ne eq => P.vertexDisjoint ne _ _
      ((label a).symm.trans ((congrArg R.get eq).trans (label b)))))
  have root : D.root∈D.topology.skeleton := D.R.skel_of_seed _ _ (List.mem_cons_self ..)
  have m := D.sound.pin_room _ root d (by
    intro m
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    exact fresh _ e) (by
      intro x h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact R.no_pin _ _ (l a) (r a) D high)
  simpa only [L,List.length_map,List.length_finRange] using m

end Row

namespace Program
variable {W : Batch F} (S : Program W K w l (hostOrder n))

/-- All the original stock is counted, including guests strictly
outside the path pool and guests which paid parity leaves. -/
theorem pin_and_bare (s : NormalStock n F) (P : (i : Fin g)→BarePacking (F i))
    (high : 2≤baseCut w K (hostOrder n)) :
    S.D.pinMass + bareStock F P + W.ids.length ≤ hostBudget n := by
  have h := series_le _ _ (fun i => (W.rows i).bare_margin (P i) (S.plans i)
    (Nat.le_trans high (S.priced i).lower))
  rw [series_add] at h
  rw [←s.full,←W.budget]
  exact Nat.add_le_add_right h _

theorem margin (s : NormalStock n F) (P : (i : Fin g)→BarePacking (F i))
    (high : 2≤baseCut w K (hostOrder n)) (stock : hostBudget n≤162*c*bareStock F P) :
    hostBudget n ≤ 162*c*(hostBudget n-S.D.pinMass) :=
  Nat.le_trans stock (Nat.mul_le_mul_left _ (by have := S.pin_and_bare s P high;omega))

end Program
end BHPT.AtomPrep.Parity
