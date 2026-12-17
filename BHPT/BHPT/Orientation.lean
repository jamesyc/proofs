module
public import BHPT.OrientationSelect
public import BHPT.BinaryInput

@[expose] public section

namespace BHPT.Orientation

open Binary
variable {v : Nat}

theorem map_name_flip (B : List (Arc v)) : (B.map Prod.swap).map name = B.map name := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => name_swap x

theorem out_swap (B : List (Arc v)) (x : Fin v) : out (B.map Prod.swap) x = entering B x := by
  simp [out,entering,load,count,List.filter_map,Function.comp_def]

def stock (p : Fin v → Nat) : List (Fin v) :=
  (List.finRange v).flatMap fun x => List.replicate (p x) x

theorem stock_length (p : Fin v → Nat) : (stock p).length = Series p := by
  simp [stock,List.length_flatMap,Series,List.finRange,List.map_ofFn,Function.comp_def]

theorem stock_member {p : Fin v → Nat} {x : Fin v} (h : x∈stock p) : 0 < p x := by
  obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp h
  have hn : (List.replicate (p j) j).length > 0 := List.length_pos_iff_exists_mem.mpr ⟨x,hm⟩
  have eq : x=j := List.eq_of_mem_replicate hm
  simpa [eq] using hn

theorem stock_load (p : Fin v → Nat) (x : Fin v) : load (stock p) id x = p x := by
  have go (L : List (Fin v)) (nd : L.Nodup) :
      load (L.flatMap fun q => List.replicate (p q) q) id x = if x∈L then p x else 0 := by
    induction L with
    | nil => simp [load,count]
    | cons y L ih =>
      rw [List.flatMap_cons]
      unfold load at *
      rw [count_append,ih (List.nodup_cons.mp nd).2]
      by_cases he : x=y
      · subst y
        simp [count,(List.nodup_cons.mp nd).1]
      · have ne : y≠x := fun h => he h.symm
        simp [count,he,ne]
  rw [stock,go _ (List.nodup_finRange v)]
  simp

theorem map_load [DecidableEq β] (L : List α) (f : α → β) (i : β) :
    load (L.map f) id i = load L f i := by
  simp [load,count,List.filter_map,Function.comp_def]

theorem shortage_balance (A : List (Arc v)) (D : Fin v → Nat)
    (mass : Series D = A.length) :
    Series (fun x => out A x-D x) = Series (fun x => D x-out A x) := by
  have hp : (fun x => (out A x-D x)+D x) = fun x => (D x-out A x)+out A x := by
    funext x
    omega
  have h := congrArg (fun f => Series f) hp
  simp only [series_map,Graph.sum_map_add] at h mass
  have h' := sum_out A
  rw [series_map] at h'
  rw [series_map,series_map]
  omega

structure Repair (A : List (Arc v)) (D : Fin v → Nat) (H F : Nat) where
  arcs : List (Arc v)
  flipped : List (Arc v)
  oldSubset : flipped ⊆ A
  changedOnce : flipped.Nodup
  literal : arcs = flipped.map Prod.swap ++ complement A flipped
  physical : (arcs.map name).Perm (A.map name)
  simple : (arcs.map name).Nodup
  noLoops : ∀ e∈arcs, e.1≠e.2
  calibrated : ∀ x, out arcs x = D x
  touchBound : ∀ x, incident flipped x ≤ H+2*F

/-- Replace chosen original two-edge paths by their reversals. All outdegree
demands are exact, physical edges unchanged, and endpoint losses are charged.
The candidate supply is required only on genuine surplus-deficit pairs. -/
theorem correct (A : List (Arc v)) (D : Fin v → Nat) (H F S : Nat)
    (hSimple : (A.map name).Nodup) (noLoops : ∀ e∈A, e.1≠e.2)
    (mass : Series D=A.length)
    (disc : ∀ x, out A x-D x+(D x-out A x) ≤ H)
    (sat : Series (fun x => out A x-D x) < F*(S+1))
    (supply : ∀ u w, D u<out A u → out A w<D w →
      2*H+4*F+S < (candidates A (u,w)).length) : Nonempty (Repair A D H F) := by
  let U := stock (fun x => out A x-D x)
  let W := stock (fun x => D x-out A x)
  let T : List (Arc v) := U.zip W
  have bal : U.length=W.length := by
    dsimp [U,W]
    rw [stock_length,stock_length,shortage_balance A D mass]
  have uf : T.map Prod.fst = U := List.map_fst_zip (Nat.le_of_eq bal)
  have wf : T.map Prod.snd = W := List.map_snd_zip (Nat.le_of_eq bal.symm)
  have left x : out T x = out A x-D x := by
    rw [out,← map_load T Prod.fst x,uf,stock_load]
  have right x : entering T x = D x-out A x := by
    rw [entering,← map_load T Prod.snd x,wf,stock_load]
  have ends {p : Arc v} (hp : p∈T) : D p.1 < out A p.1 ∧ out A p.2 < D p.2 := by
    have e := List.of_mem_zip hp
    have he := stock_member e.1
    have hf := stock_member e.2
    omega
  let I : Input A T H F S := {
    noLoops := noLoops
    taskEnds := fun p hp eq => by
      have h := ends hp
      rw [eq] at h
      omega
    charge := fun x => by rw [left,right]; exact disc x
    sat := by
      have h := congrArg List.length uf
      rw [List.length_map,stock_length] at h
      exact h.symm ▸ sat
    supply := fun p hp => supply p.1 p.2 (ends hp).1 (ends hp).2
  }
  obtain ⟨R,h,eq⟩ := find_plan I T (.refl T)
  let B := retired R
  let C := B.map Prod.swap ++ complement A B
  have part := complement_partition (List.Pairwise.of_map name (fun _ _ h e => h (congrArg name e)) hSimple)
      h.unique h.used
  have physical : (C.map name).Perm (A.map name) := by
    simp only [C,List.map_append,map_name_flip]
    exact by simpa only [List.map_append] using part.map name
  refine ⟨⟨C,B,h.used,h.unique,rfl,physical,physical.symm.nodup hSimple,?_,?_,?_⟩⟩
  · intro e he
    rw [List.mem_append] at he
    rcases he with hr | hk
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact (noLoops a (h.used ha)).symm
    · exact noLoops e (List.mem_filter.mp hk).1
  · intro x
    have hp := load_perm part Prod.fst x
    change out (B++complement A B) x = out A x at hp
    change count (B++complement A B) _ = _ at hp
    rw [count_append] at hp
    obtain ⟨ht,hw⟩ := loads_retired R x
    rw [eq,left] at ht
    rw [eq,right] at hw
    have c_eq : out C x = entering B x+out (complement A B) x := by
      change load (B.map Prod.swap ++ complement A B) Prod.fst x = _
      rw [show load (B.map Prod.swap ++ complement A B) Prod.fst x =
        out (B.map Prod.swap) x+out (complement A B) x by exact count_append ..,out_swap]
    change out B x+out (complement A B) x=out A x at hp
    change out B x = _ at ht
    change entering B x = _ at hw
    omega
  · intro x
    have ee := both_load_eq_incident B x (fun e he => noLoops e (h.used he))
    obtain ⟨ht,hw⟩ := loads_retired R x
    rw [eq,left] at ht
    rw [eq,right] at hw
    have hd := disc x
    have hm := h.mids x
    change out B x = _ at ht
    change entering B x = _ at hw
    omega

end BHPT.Orientation
